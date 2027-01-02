/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The rounds of `src/arm_hashes.rs`, as Aeneas translated them. A lane keeps sixteen words of the schedule in four
registers that do not move: the next four words take the place of the oldest four. What a lane holds is said here in
the words of FIPS 180-4, and every hash that this file of the crate computes ends in `finish_from_round_16_spec`.
-/
import ShrincsProofs.Rust.ArmLanes
import ShrincsProofs.Rust.RoundsByNumber

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.RoundsByNumber

namespace ShrincsProofs.Rust.ArmRounds

open bitcoin2050_shrincs

/-! ## What a lane holds -/

/-- A register holds the words `4 * group` to `4 * group + 3` of the schedule of a block. -/
def Holds (block : List Word) (group : Nat) (register : Arm.Register) : Prop :=
  ∀ place, place < 4 → Arm.word register place = wordAt block (4 * group + place)

/-- The constants of the rounds `4 * group` to `4 * group + 3`. -/
def Constants (group : Nat) (register : Arm.Register) : Prop :=
  ∀ place, place < 4 → Arm.word register place = roundConstants.getD (4 * group + place) 0

/-- A lane after `4 * groups` rounds of a block, which holds sixteen words of the schedule, from `4 * oldest` on. -/
def Running (start : HashWords) (block : List Word) (groups oldest : Nat) (lane : arm_hashes.Lane) : Prop :=
  Arm.hashOf lane.abcd lane.efgh = after start block (4 * groups) ∧
  ∀ group, oldest ≤ group → group < oldest + 4 →
    ∃ register, lane.words.val[group % 4]? = some register ∧ Holds block group register

/-- Two instructions are four rounds, in `after`. -/
theorem four_more_rounds (start : HashWords) (block : List Word) (group : Nat) (abcd efgh register constants : Arm.Register)
    (before : Arm.hashOf abcd efgh = after start block (4 * group)) (holds : Holds block group register)
    (constants_are : Constants group constants) :
    Arm.hashOf (Arm.sha256h abcd efgh (Arm.addWords register constants))
        (Arm.sha256h2 efgh abcd (Arm.addWords register constants)) = after start block (4 * (group + 1)) := by
  rw [Arm.sha256h_is_four_rounds abcd efgh _ (fun place => Arm.word constants place) (fun place => Arm.word register place)
    (fun place small => Arm.word_addWords register constants place small), before]
  simp only [holds 0 (by omega), holds 1 (by omega), holds 2 (by omega), holds 3 (by omega), constants_are 0 (by omega),
    constants_are 1 (by omega), constants_are 2 (by omega), constants_are 3 (by omega)]
  rfl

theorem four_rounds_spec (PLACE : Std.Usize) (lane : arm_hashes.Lane) (constants : Arm.Register) (start : HashWords)
    (block : List Word) (groups oldest : Nat) (place_is : PLACE.val = groups % 4) (held : oldest ≤ groups)
    (still : groups < oldest + 4) (constants_are : Constants groups constants) (running : Running start block groups oldest lane) :
    arm_hashes.Lane.four_rounds PLACE lane constants ⦃ next => Running start block (groups + 1) oldest next ⦄ := by
  obtain ⟨register, register_is, holds⟩ := running.2 groups held still
  rw [← place_is] at register_is
  unfold arm_hashes.Lane.four_rounds arm_vectors.sum
  simp only [array_read _ _ _ register_is, bind_ok, core.core_arch.arm_shared.neon.generated.vaddq_u32,
    core.core_arch.arm_shared.neon.generated.vsha256hq_u32, core.core_arch.arm_shared.neon.generated.vsha256h2q_u32,
    WP.spec_ok]
  exact ⟨four_more_rounds start block groups _ _ _ _ running.1 holds constants_are, running.2⟩

/-- The place `more` after `PLACE`, round the four. -/
theorem place_after (PLACE more : Std.Usize) (small : PLACE.val < 4) (few : more.val < 4) :
    ∃ sum place, PLACE + more = ok sum ∧ sum % arm_vectors.WORDS_PER_VECTOR = ok place ∧
      place.val = (PLACE.val + more.val) % 4 := by
  have four : arm_vectors.WORDS_PER_VECTOR.val = 4 := by simp [arm_vectors.WORDS_PER_VECTOR]
  obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := PLACE) (y := more) (by scalar_tac))
  obtain ⟨place, place_is, place_value⟩ :=
    value_of_spec (Usize.rem_spec sum (y := arm_vectors.WORDS_PER_VECTOR) (by rw [four]; omega))
  exact ⟨sum, place, sum_is, place_is, by rw [place_value, four, sum_value]⟩

theorem extend_words_spec (PLACE : Std.Usize) (lane : arm_hashes.Lane) (start : HashWords) (block : List Word)
    (length : block.length = 16) (groups oldest : Nat) (place_is : PLACE.val = oldest % 4) (room : oldest + 4 < 16)
    (running : Running start block groups oldest lane) :
    arm_hashes.Lane.extend_words PLACE lane ⦃ next => Running start block groups (oldest + 1) next ⦄ := by
  obtain ⟨v0, v0_is, h0⟩ := running.2 oldest (by omega) (by omega)
  obtain ⟨v1, v1_is, h1⟩ := running.2 (oldest + 1) (by omega) (by omega)
  obtain ⟨v2, v2_is, h2⟩ := running.2 (oldest + 2) (by omega) (by omega)
  obtain ⟨v3, v3_is, h3⟩ := running.2 (oldest + 3) (by omega) (by omega)
  have small : PLACE.val < 4 := by omega
  obtain ⟨s1, p1, s1_is, p1_is, p1_value⟩ := place_after PLACE 1#usize small (by simp)
  obtain ⟨s2, p2, s2_is, p2_is, p2_value⟩ := place_after PLACE 2#usize small (by simp)
  obtain ⟨s3, p3, s3_is, p3_is, p3_value⟩ := place_after PLACE 3#usize small (by simp)
  rw [← place_is] at v0_is
  rw [show (oldest + 1) % 4 = p1.val by rw [p1_value, place_is]; simp] at v1_is
  rw [show (oldest + 2) % 4 = p2.val by rw [p2_value, place_is]; simp] at v2_is
  rw [show (oldest + 3) % 4 = p3.val by rw [p3_value, place_is]; simp] at v3_is
  unfold arm_hashes.Lane.extend_words
  simp only [s1_is, s2_is, s3_is, p1_is, p2_is, p3_is, array_read _ _ _ v0_is, array_read _ _ _ v1_is,
    array_read _ _ _ v2_is, array_read _ _ _ v3_is, bind_ok, core.core_arch.arm_shared.neon.generated.vsha256su0q_u32,
    core.core_arch.arm_shared.neon.generated.vsha256su1q_u32, array_write _ _ _ _ v0_is, WP.spec_ok]
  refine ⟨running.1, fun group from_oldest before => ?_⟩
  rw [Array.set_val_eq]
  by_cases new : group = oldest + 4
  · subst new
    have here : (oldest + 4) % 4 = PLACE.val := by omega
    refine ⟨_, by rw [here, List.getElem?_set_self (List.getElem?_eq_some_iff.mp v0_is).1], ?_⟩
    obtain ⟨n0, n1, n2, n3⟩ := Arm.next_four_words v0 v1 v2 v3
    have next (t t2 t7 t15 t16 : Nat) (from_16 : 16 ≤ t) (inside : t < 64) (is2 : t2 = t - 2) (is7 : t7 = t - 7)
        (is15 : t15 = t - 15) (is16 : t16 = t - 16) : wordAt block t = smallSigma1 (wordAt block t2) + wordAt block t7
          + smallSigma0 (wordAt block t15) + wordAt block t16 := by
      subst is2 is7 is15 is16; exact wordAt_next block length t from_16 inside
    rw [h3 2 (by omega), h2 1 (by omega), h0 1 (by omega), h0 0 (by omega),
      ← next (4 * (oldest + 4) + 0) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at n0
    rw [h3 3 (by omega), h2 2 (by omega), h0 2 (by omega), h0 1 (by omega),
      ← next (4 * (oldest + 4) + 1) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at n1
    rw [n0, h2 3 (by omega), h0 3 (by omega), h0 2 (by omega),
      ← next (4 * (oldest + 4) + 2) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at n2
    rw [n1, h3 0 (by omega), h1 0 (by omega), h0 3 (by omega),
      ← next (4 * (oldest + 4) + 3) _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at n3
    intro place small_place
    rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl
    · exact n0
    · exact n1
    · exact n2
    · exact n3
  · obtain ⟨register, register_is, holds⟩ := running.2 group (by omega) (by omega)
    exact ⟨register, by rw [List.getElem?_set_ne (by omega)]; exact register_is, holds⟩

/-! ## The constants -/

theorem load_words_spec (words : Array Std.U32 4#usize) :
    arm_vectors.load_words words ⦃ vector => Arm.words vector = wordsOf words ⦄ := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ := four_elements words
  have shifted (value : Std.U64) : value <<< 32#i32 = ok ⟨value.bv <<< 32⟩ := rfl
  unfold arm_vectors.load_words
  rw [read_place _ _ 0#usize w0 rfl, read_place _ _ 1#usize w1 rfl, read_place _ _ 2#usize w2 rfl,
    read_place _ _ 3#usize w3 rfl]
  simp only [bind_ok, lift, shifted, core.core_arch.arm_shared.neon.generated.vcreate_u64,
    core.core_arch.arm_shared.neon.generated.vcombine_u64, core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u64,
    WP.spec_ok]
  exact (congrArg Arm.words (congrArg₂ Arm.insUpperHalf (joined_halves w0.bv w1.bv) (joined_halves w2.bv w3.bv))).trans
    (words_insUpperHalf w0.bv w1.bv w2.bv w3.bv)

theorem round_constants_spec (group : Std.Usize) (inside : group.val < 16) :
    arm_vectors.round_constants group ⦃ constants => Constants group.val constants ⦄ := by
  unfold arm_vectors.round_constants
  simp only [lift, bind_ok]
  apply WP.spec_bind constants_by_fours
  rintro groups ⟨groups_length, groups_are⟩
  have group_is := List.getElem?_eq_getElem (l := groups.val) (i := group.val) (by omega)
  simp only [slice_read _ _ _ group_is, bind_ok]
  apply WP.spec_mono (load_words_spec _)
  intro constants constants_are place small
  have read := groups_are _ _ group_is
  rw [← constants_are] at read
  have at_place : (Arm.words constants)[place]? = some (roundConstants.getD (4 * group.val + place) 0) := by
    have constants_length : roundConstants.length = 64 := rfl
    rw [read, List.getElem?_take, ite_eq_left small, List.getElem?_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl <;>
    simpa [Arm.words] using at_place

/-! ## Every lane -/

/-- Each lane is as `Running` says, for a start and a block of its own. -/
def AllRunning {COUNT : Std.Usize} (starts : Nat → HashWords) (blocks : Nat → List Word) (groups oldest : Nat)
    (lanes : Array arm_hashes.Lane COUNT) : Prop :=
  ∀ place lane, lanes.val[place]? = some lane → Running (starts place) (blocks place) groups oldest lane

/-- What a loop over the lanes leaves, when it changes each as it must. -/
theorem all_running_next {COUNT : Std.Usize} {starts : Nat → HashWords} {blocks : Nat → List Word}
    {groups oldest groups_next oldest_next : Nat} {lanes next : Array arm_hashes.Lane COUNT}
    (running : AllRunning starts blocks groups oldest lanes)
    (places : ∀ place before, lanes.val[place]? = some before → ∃ lane, next.val[place]? = some lane ∧
      (Running (starts place) (blocks place) groups oldest before →
        Running (starts place) (blocks place) groups_next oldest_next lane)) :
    AllRunning starts blocks groups_next oldest_next next := by
  intro place lane lane_is
  have inside : place < lanes.val.length := by
    have := (List.getElem?_eq_some_iff.mp lane_is).1
    simpa using this
  obtain ⟨other, other_is, changed⟩ := places place _ (List.getElem?_eq_getElem inside)
  rw [lane_is] at other_is
  cases other_is
  exact changed (running place _ (List.getElem?_eq_getElem inside))

/-- A `Result` that keeps a promise under a condition, when it returns without it. -/
theorem value_under {α : Type} {program : Result α} {condition : Prop} {promise : α → Prop} {value : α}
    (is : program = ok value) (kept : condition → program ⦃ promise ⦄) : condition → promise value :=
  fun holds => by have := kept holds; rwa [is, WP.spec_ok] at this

theorem four_rounds_returns (PLACE : Std.Usize) (small : PLACE.val < 4) (lane : arm_hashes.Lane) (constants : Arm.Register) :
    ∃ next, arm_hashes.Lane.four_rounds PLACE lane constants = ok next := by
  unfold arm_hashes.Lane.four_rounds arm_vectors.sum
  simp only [array_read _ _ _ (List.getElem?_eq_getElem (l := lane.words.val) (i := PLACE.val) (by simpa using small)),
    bind_ok, core.core_arch.arm_shared.neon.generated.vaddq_u32,
    core.core_arch.arm_shared.neon.generated.vsha256hq_u32, core.core_arch.arm_shared.neon.generated.vsha256h2q_u32]
  exact ⟨_, rfl⟩

theorem extend_words_returns (PLACE : Std.Usize) (small : PLACE.val < 4) (lane : arm_hashes.Lane) :
    ∃ next, arm_hashes.Lane.extend_words PLACE lane = ok next := by
  have read (place : Std.Usize) (low : place.val < 4) :=
    array_read lane.words place _ (List.getElem?_eq_getElem (by simpa using low))
  obtain ⟨s1, p1, s1_is, p1_is, p1_value⟩ := place_after PLACE 1#usize small (by simp)
  obtain ⟨s2, p2, s2_is, p2_is, p2_value⟩ := place_after PLACE 2#usize small (by simp)
  obtain ⟨s3, p3, s3_is, p3_is, p3_value⟩ := place_after PLACE 3#usize small (by simp)
  unfold arm_hashes.Lane.extend_words
  simp only [s1_is, s2_is, s3_is, p1_is, p2_is, p3_is, read p1 (by omega), read p2 (by omega), read p3 (by omega),
    read PLACE small, bind_ok, core.core_arch.arm_shared.neon.generated.vsha256su0q_u32,
    core.core_arch.arm_shared.neon.generated.vsha256su1q_u32,
    array_write lane.words PLACE _ _ (List.getElem?_eq_getElem (by simpa using small))]
  exact ⟨_, rfl⟩

theorem last_rounds_spec {COUNT : Std.Usize} (PLACE : Std.Usize) (lanes : Array arm_hashes.Lane COUNT)
    (group : Std.Usize) (starts : Nat → HashWords) (blocks : Nat → List Word) (oldest : Nat) (inside : group.val < 16)
    (place_is : PLACE.val = group.val % 4) (held : oldest ≤ group.val) (still : group.val < oldest + 4)
    (running : AllRunning starts blocks group.val oldest lanes) :
    arm_hashes.last_rounds PLACE lanes group ⦃ next => AllRunning starts blocks (group.val + 1) oldest next ⦄ := by
  unfold arm_hashes.last_rounds arm_hashes.last_rounds_loop
  apply WP.spec_bind (round_constants_spec group inside)
  intro constants constants_are
  apply WP.spec_mono (every_place_of_array (fun place before lane =>
    Running (starts place) (blocks place) group.val oldest before →
      Running (starts place) (blocks place) (group.val + 1) oldest lane) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside_lanes current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside_lanes
    obtain ⟨changed, changed_is⟩ := four_rounds_returns PLACE (by omega) before constants
    unfold arm_hashes.last_rounds_loop.body
    simp only [below, ↓reduceIte, array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, changed_is, next_is, WP.spec_ok]
    exact ⟨_, _, rfl, next_value, value_under changed_is fun now =>
      four_rounds_spec PLACE before constants _ _ _ _ place_is held still constants_are now⟩
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.last_rounds_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro next places
  exact all_running_next running places

theorem extending_rounds_spec {COUNT : Std.Usize} (PLACE : Std.Usize) (lanes : Array arm_hashes.Lane COUNT)
    (group : Std.Usize) (starts : Nat → HashWords) (blocks : Nat → List Word) (inside : group.val < 12)
    (lengths : ∀ place, place < COUNT.val → (blocks place).length = 16) (place_is : PLACE.val = group.val % 4)
    (running : AllRunning starts blocks group.val group.val lanes) :
    arm_hashes.extending_rounds PLACE lanes group ⦃ next =>
      AllRunning starts blocks (group.val + 1) (group.val + 1) next ⦄ := by
  unfold arm_hashes.extending_rounds arm_hashes.extending_rounds_loop
  apply WP.spec_bind (round_constants_spec group (by omega))
  intro constants constants_are
  apply WP.spec_mono (every_place_of_array (fun place before lane =>
    Running (starts place) (blocks place) group.val group.val before →
      Running (starts place) (blocks place) (group.val + 1) (group.val + 1) lane) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside_lanes current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside_lanes
    obtain ⟨rounded, rounded_is⟩ := four_rounds_returns PLACE (by omega) before constants
    obtain ⟨changed, changed_is⟩ := extend_words_returns PLACE (by omega) rounded
    have again : (Aeneas.Std.Array.set current index rounded).val[index.val]? = some rounded := by
      rw [Array.set_val_eq, List.getElem?_set_self (by simpa using inside_lanes)]
    unfold arm_hashes.extending_rounds_loop.body
    simp only [below, ↓reduceIte, array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, rounded_is,
      array_read_mut _ _ _ again, changed_is, next_is, WP.spec_ok]
    refine ⟨changed, _, ?_, next_value, fun now => ?_⟩
    · congr 2
      apply Aeneas.Std.Array.ext
      simp only [Array.set_val_eq, List.set_set]
    · have rounded_running := value_under rounded_is (fun now =>
        four_rounds_spec PLACE before constants _ _ _ _ place_is (by omega) (by omega) constants_are now) now
      exact value_under changed_is (fun now =>
        extend_words_spec PLACE rounded _ _ (lengths _ inside_lanes) _ _ place_is (by omega) now) rounded_running
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.extending_rounds_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro next places
  exact all_running_next running places

theorem sixteen_extending_rounds_spec {COUNT : Std.Usize} (lanes : Array arm_hashes.Lane COUNT) (first : Std.Usize)
    (starts : Nat → HashWords) (blocks : Nat → List Word) (inside : first.val + 4 ≤ 12) (aligned : first.val % 4 = 0)
    (lengths : ∀ place, place < COUNT.val → (blocks place).length = 16)
    (running : AllRunning starts blocks first.val first.val lanes) :
    arm_hashes.sixteen_extending_rounds lanes first ⦃ next =>
      AllRunning starts blocks (first.val + 4) (first.val + 4) next ⦄ := by
  have later (more : Std.Usize) (few : more.val < 4) : ∃ sum, first + more = ok sum ∧ sum.val = first.val + more.val :=
    value_of_spec (Usize.add_spec (x := first) (y := more) (by scalar_tac))
  obtain ⟨g1, g1_is, g1_value⟩ := later 1#usize (by simp)
  obtain ⟨g2, g2_is, g2_value⟩ := later 2#usize (by simp)
  obtain ⟨g3, g3_is, g3_value⟩ := later 3#usize (by simp)
  have one : (1#usize).val = 1 := by simp
  have two : (2#usize).val = 2 := by simp
  have three : (3#usize).val = 3 := by simp
  rw [one] at g1_value
  rw [two] at g2_value
  rw [three] at g3_value
  unfold arm_hashes.sixteen_extending_rounds
  apply WP.spec_bind (extending_rounds_spec 0#usize lanes first starts blocks (by omega) lengths (by simp; omega) running)
  intro lanes1 running1
  simp only [g1_is, g2_is, g3_is, bind_ok]
  rw [← g1_value] at running1
  apply WP.spec_bind (extending_rounds_spec 1#usize lanes1 g1 starts blocks (by omega) lengths (by simp; omega) running1)
  intro lanes2 running2
  rw [show g1.val + 1 = g2.val by omega] at running2
  apply WP.spec_bind (extending_rounds_spec 2#usize lanes2 g2 starts blocks (by omega) lengths (by simp; omega) running2)
  intro lanes3 running3
  rw [show g2.val + 1 = g3.val by omega] at running3
  apply WP.spec_mono (extending_rounds_spec 3#usize lanes3 g3 starts blocks (by omega) lengths (by simp; omega) running3)
  intro lanes4 running4
  rwa [show g3.val + 1 = first.val + 4 by omega] at running4

/-! ## The end of a block -/

/-- A register holds the first four words of the compression of a block: the 16 bytes of an output. -/
def Hashed (start : HashWords) (block : List Word) (output : Arm.Register) : Prop :=
  Arm.words output = [(compress start block).a, (compress start block).b, (compress start block).c, (compress start block).d]

/-- **From the round 16 to the end of the block**, on every lane: what every whole construction goes through. -/
theorem finish_from_round_16_spec {COUNT : Std.Usize} (self : arm_hashes.Start) (lanes : Array arm_hashes.Lane COUNT)
    (start : HashWords) (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Nat → List Word)
    (lengths : ∀ place, place < COUNT.val → (blocks place).length = 16)
    (running : AllRunning (fun _ => start) blocks 4 4 lanes) :
    arm_hashes.Start.finish_from_round_16 self lanes ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → Hashed start (blocks place) output ⦄ := by
  unfold arm_hashes.Start.finish_from_round_16
  apply WP.spec_bind (sixteen_extending_rounds_spec lanes 4#usize _ blocks (by simp) (by simp) lengths running)
  intro lanes1 running1
  apply WP.spec_bind (sixteen_extending_rounds_spec lanes1 8#usize _ blocks (by simp) (by simp) lengths running1)
  intro lanes2 running2
  apply WP.spec_bind (last_rounds_spec 0#usize lanes2 12#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running2)
  intro lanes3 running3
  apply WP.spec_bind (last_rounds_spec 1#usize lanes3 13#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running3)
  intro lanes4 running4
  apply WP.spec_bind (last_rounds_spec 2#usize lanes4 14#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running4)
  intro lanes5 running5
  apply WP.spec_bind (round_constants_spec 15#usize (by simp))
  intro constants constants_are
  simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
  unfold arm_hashes.Start.finish_from_round_16_loop
  apply WP.spec_mono (every_place_of_array (fun place _ output => Hashed start (blocks place) output) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside_lanes current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside_lanes
    have lane_is := List.getElem?_eq_getElem (l := lanes5.val) (i := index.val) (by simpa using inside_lanes)
    have lane_running := running5 _ _ lane_is
    obtain ⟨register, register_is, holds⟩ := lane_running.2 15 (by omega) (by omega)
    unfold arm_hashes.Start.finish_from_round_16_loop.body arm_vectors.sum
    simp only [below, ↓reduceIte, array_read _ _ _ lane_is, array_read _ 3#usize _ register_is, bind_ok,
      core.core_arch.arm_shared.neon.generated.vaddq_u32, core.core_arch.arm_shared.neon.generated.vsha256hq_u32,
      array_write _ _ _ _ current_is, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, ?_⟩
    have all := four_more_rounds start (blocks index.val) 15 _ _ _ _ lane_running.1 holds constants_are
    rw [show 4 * (15 + 1) = 64 from rfl, after_all _ _ (lengths _ inside_lanes)] at all
    rw [Hashed, Arm.words_addWords, compress, ← all, ← start_is]
    rfl
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.Start.finish_from_round_16_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro outputs places place output output_is
  have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp output_is).1
  obtain ⟨other, other_is, good⟩ := places place _ (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
  rw [output_is] at other_is
  cases other_is
  exact good

end ShrincsProofs.Rust.ArmRounds
