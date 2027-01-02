/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The engine of the Rust crate on the SHA-2 instructions of 64-bit Arm processors (`src/sha256_arm_lanes.rs`), as Aeneas
translated it, computes the compression of FIPS 180-4 on every lane, for every state and every block. Each instruction
does what `Spec/Instructions/Arm.lean` says.
-/
import ShrincsProofs.Spec.Instructions.ArmLemmas
import ShrincsProofs.Spec.Sha256Lemmas
import ShrincsProofs.Rust.Chunks
import ShrincsProofs.Rust.Copies
import ShrincsProofs.Rust.Sha256

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops

namespace ShrincsProofs.Rust.ArmLanes

open bitcoin2050_shrincs

/-! ## Words and registers -/

theorem shifted_half (value : Std.U64) : value <<< 32#u32 = ok ⟨value.bv <<< 32⟩ := rfl

theorem joined_halves (low high : Word) :
    (low.setWidth 64 ||| high.setWidth 64 <<< 32 : BitVec 64) = high ++ low := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases lower : bit < 32
  · simp [lower, inside]
  · have small : bit - 32 < 64 := by omega
    simp [lower, inside, small, BitVec.getLsbD_of_ge low bit (by omega)]

/-- Two halves of a register, each made of two words. -/
theorem words_insUpperHalf (w0 w1 w2 w3 : Word) :
    Arm.words (Arm.insUpperHalf (w1 ++ w0) (w3 ++ w2)) = [w0, w1, w2, w3] := by
  have same : Arm.insUpperHalf (w1 ++ w0) (w3 ++ w2) = w3 ++ w2 ++ w1 ++ w0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit _
    simp only [Arm.insUpperHalf, BitVec.getLsbD_append]
    by_cases below1 : bit < 32
    · simp [below1, show bit < 64 by omega]
    · by_cases below2 : bit < 64
      · simp [below1, below2, show bit - 32 < 32 by omega]
      · by_cases below3 : bit < 96
        · simp [below1, below2, show ¬ bit - 32 < 32 by omega, show bit - 64 < 32 by omega,
            show bit - 32 - 32 = bit - 64 by omega]
        · simp [below1, below2, show ¬ bit - 32 < 32 by omega, show ¬ bit - 64 < 32 by omega,
            show bit - 32 - 32 = bit - 64 by omega]
  rw [same]
  simp only [Arm.words, Arm.word0_append, Arm.word1_append, Arm.word2_append, Arm.word3_append]

/-- `load_words` puts the first word in the lowest place. -/
theorem load_words_spec (words : Array Std.U32 4#usize) :
    sha256_arm_lanes.load_words words ⦃ vector => Arm.words vector = wordsOf words ⦄ := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ := four_elements words
  unfold sha256_arm_lanes.load_words sha256_arm_lanes.BITS_PER_LANE
  rw [read_place _ _ 0#usize w0 rfl, read_place _ _ 1#usize w1 rfl, read_place _ _ 2#usize w2 rfl,
    read_place _ _ 3#usize w3 rfl]
  simp only [bind_ok, lift, shifted_half, core.core_arch.arm_shared.neon.generated.vcreate_u32,
    core.core_arch.arm_shared.neon.generated.vcombine_u32, WP.spec_ok]
  exact (congrArg Arm.words (congrArg₂ Arm.insUpperHalf (joined_halves w0.bv w1.bv) (joined_halves w2.bv w3.bv))).trans
    (words_insUpperHalf w0.bv w1.bv w2.bv w3.bv)

/-- The eight variables that a lane holds. -/
def laneHash (lane : sha256_arm_lanes.LaneVectors) : HashWords := Arm.hashOf lane.abcd lane.efgh

/-- The sixteen words of the schedule that a lane holds, the next one first. -/
def laneWords (lane : sha256_arm_lanes.LaneVectors) : List Word := lane.schedule.val.flatMap Arm.words

theorem load_state_spec (state : Array Std.U32 8#usize) :
    sha256_arm_lanes.load_state state ⦃ result => Arm.hashOf result.1 result.2 = hashWordsOf state ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words state
  unfold sha256_arm_lanes.load_state
  rw [read_known _ _ 0#usize a rfl, read_known _ _ 1#usize b rfl, read_known _ _ 2#usize c rfl,
    read_known _ _ 3#usize d rfl, read_known _ _ 4#usize e rfl, read_known _ _ 5#usize f rfl,
    read_known _ _ 6#usize g rfl, read_known _ _ 7#usize h rfl]
  simp only [bind_ok]
  apply WP.spec_bind (load_words_spec _); intro abcd abcd_is
  apply WP.spec_bind (load_words_spec _); intro efgh efgh_is
  simp only [Arm.words, wordsOf, Array.make_val, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    at abcd_is efgh_is
  obtain ⟨a_is, b_is, c_is, d_is⟩ := abcd_is
  obtain ⟨e_is, f_is, g_is, h_is⟩ := efgh_is
  simp only [WP.spec_ok, hashWordsOf_make, Arm.hashOf, f_is, e_is, b_is, a_is, h_is, g_is, d_is, c_is]

theorem store_words_spec (vector : core.core_arch.arm_shared.neon.uint32x4_t) :
    sha256_arm_lanes.store_words vector ⦃ words => ∃ w0 w1 w2 w3, words = Array.make 4#usize [w0, w1, w2, w3] ∧
      w0.bv = Arm.word vector 0 ∧ w1.bv = Arm.word vector 1 ∧ w2.bv = Arm.word vector 2 ∧
      w3.bv = Arm.word vector 3 ⦄ := by
  unfold sha256_arm_lanes.store_words
  simp only [core.core_arch.arm_shared.neon.generated.vgetq_lane_u32, bind_ok, WP.spec_ok]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem store_state_spec (lane : sha256_arm_lanes.LaneVectors) :
    sha256_arm_lanes.store_state lane.abcd lane.efgh ⦃ state => hashWordsOf state = laneHash lane ⦄ := by
  unfold sha256_arm_lanes.store_state
  apply WP.spec_bind (store_words_spec lane.abcd)
  rintro _ ⟨a, b, c, d, rfl, a_is, b_is, c_is, d_is⟩
  rw [read_place _ _ 0#usize a rfl, read_place _ _ 1#usize b rfl, read_place _ _ 2#usize c rfl,
    read_place _ _ 3#usize d rfl]
  simp only [bind_ok]
  apply WP.spec_bind (store_words_spec lane.efgh)
  rintro _ ⟨e, f, g, h, rfl, e_is, f_is, g_is, h_is⟩
  rw [read_place _ _ 0#usize e rfl, read_place _ _ 1#usize f rfl, read_place _ _ 2#usize g rfl,
    read_place _ _ 3#usize h rfl]
  simp only [bind_ok, WP.spec_ok, hashWordsOf_make, laneHash, Arm.hashOf, f_is, e_is, b_is, a_is, h_is, g_is, d_is, c_is]

/-! ## Four rounds -/

/-- The four constants of a group of rounds, in a register. -/
def ConstantsAt (first : Nat) (constants : core.core_arch.arm_shared.neon.uint32x4_t) : Prop :=
  Arm.words constants = (roundConstants.drop first).take 4

theorem constantsAt_each (first : Nat) (constants : core.core_arch.arm_shared.neon.uint32x4_t) (are : ConstantsAt first constants)
    (place : Nat) (small : place < 4) (inside : first + place < roundConstants.length) :
    Arm.word constants place = roundConstants[first + place] := by
  have read : ((roundConstants.drop first).take 4)[place]? = some roundConstants[first + place] := by
    rw [List.getElem?_take, ite_eq_left small, List.getElem?_drop, List.getElem?_eq_getElem inside]
  rw [← are] at read
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl <;>
    simpa [Arm.words] using read

theorem roundsFrom_none (first : Nat) (words : HashWords) : roundsFrom first words [] = words := by simp [roundsFrom]

/-- **Four rounds of the code are four rounds of the standard**, on the first vector of the schedule, which then goes
last. -/
theorem four_rounds_spec (lane : sha256_arm_lanes.LaneVectors) (constants : core.core_arch.arm_shared.neon.uint32x4_t) (first : Nat)
    (inside : first + 4 ≤ 64) (are : ConstantsAt first constants) (v0 v1 v2 v3 : core.core_arch.arm_shared.neon.uint32x4_t)
    (schedule_is : lane.schedule = Array.make 4#usize [v0, v1, v2, v3]) :
    sha256_arm_lanes.four_rounds lane constants ⦃ result =>
      laneHash result = roundsFrom first (laneHash lane) (Arm.words v0) ∧
      result.schedule = Array.make 4#usize [v1, v2, v3, v0] ⦄ := by
  have constants_length : roundConstants.length = 64 := rfl
  unfold sha256_arm_lanes.four_rounds
  rw [schedule_is, read_place _ _ 0#usize v0 rfl, read_place _ _ 1#usize v1 rfl, read_place _ _ 2#usize v2 rfl,
    read_place _ _ 3#usize v3 rfl]
  simp only [bind_ok, core.core_arch.arm_shared.neon.generated.vaddq_u32, core.core_arch.arm_shared.neon.generated.vsha256hq_u32,
    core.core_arch.arm_shared.neon.generated.vsha256h2q_u32, WP.spec_ok, and_true]
  have k0 := constantsAt_each first constants are 0 (by omega) (by omega)
  have k1 := constantsAt_each first constants are 1 (by omega) (by omega)
  have k2 := constantsAt_each first constants are 2 (by omega) (by omega)
  have k3 := constantsAt_each first constants are 3 (by omega) (by omega)
  rw [laneHash]
  refine (Arm.sha256h_is_four_rounds lane.abcd lane.efgh _ (fun place => Arm.word constants place) (fun place => Arm.word v0 place)
    (fun place small => Arm.word_addWords v0 constants place small)).trans ?_
  rw [Arm.words, roundsFrom_cons _ _ _ _ (by omega), roundsFrom_cons _ _ _ _ (by omega),
    roundsFrom_cons _ _ _ _ (by omega), roundsFrom_cons _ _ _ _ (by omega), roundsFrom_none]
  simp only [k0, k1, k2, k3]
  rfl

/-- **Four rounds, and the next four words of the schedule in the place of those they used.** -/
theorem four_rounds_extending_schedule_spec (lane : sha256_arm_lanes.LaneVectors)
    (constants : core.core_arch.arm_shared.neon.uint32x4_t) (first : Nat) (inside : first + 4 ≤ 64)
    (are : ConstantsAt first constants) (v0 v1 v2 v3 : core.core_arch.arm_shared.neon.uint32x4_t)
    (schedule_is : lane.schedule = Array.make 4#usize [v0, v1, v2, v3]) :
    sha256_arm_lanes.four_rounds_extending_schedule lane constants ⦃ result =>
      laneHash result = roundsFrom first (laneHash lane) (Arm.words v0) ∧
      ∃ next, result.schedule = Array.make 4#usize [v1, v2, v3, next] ∧
        ∀ before, extended (before ++ (Arm.words v0 ++ Arm.words v1 ++ Arm.words v2 ++ Arm.words v3)) 4
          = (before ++ Arm.words v0) ++ (Arm.words v1 ++ Arm.words v2 ++ Arm.words v3 ++ Arm.words next) ⦄ := by
  unfold sha256_arm_lanes.four_rounds_extending_schedule
  rw [schedule_is, read_place _ _ 0#usize v0 rfl, read_place _ _ 1#usize v1 rfl, read_place _ _ 2#usize v2 rfl,
    read_place _ _ 3#usize v3 rfl]
  simp only [bind_ok]
  apply WP.spec_bind (four_rounds_spec lane constants first inside are v0 v1 v2 v3 schedule_is)
  rintro rounded ⟨hash_is, _⟩
  simp only [core.core_arch.arm_shared.neon.generated.vsha256su0q_u32,
    core.core_arch.arm_shared.neon.generated.vsha256su1q_u32, bind_ok, WP.spec_ok]
  refine ⟨hash_is, _, rfl, fun before => ?_⟩
  obtain ⟨n0_is, n1_is, n2_is, n3_is⟩ := Arm.next_four_words v0 v1 v2 v3
  simp only [Arm.words, List.cons_append, List.nil_append]
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 n0_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 n1_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 n2_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 n3_is).trans ?_
  simp [extended]

/-! ## The words of a block, and the constants -/

/-- `groups_of_four` cuts the words by fours. -/
theorem groups_of_four_spec (words : Slice Std.U32) :
    arm_vectors.whole_chunks 4#usize words ⦃ groups => groups.val.length = words.val.length / 4 ∧
      ∀ place group, groups.val[place]? = some group →
        wordsOf group = ((words.val.map (·.bv)).drop (4 * place)).take 4 ⦄ := by
  unfold arm_vectors.whole_chunks
  rw [as_chunks_is _ _ (by simp)]
  simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
  refine ⟨wholeChunks_length 4#usize words, fun place group there => ?_⟩
  rw [wordsOf, wholeChunks_get _ _ _ _ there, List.map_take, List.map_drop]
  rfl

theorem four_fours (words : List Word) (length : words.length = 16) :
    (words.drop (4 * 0)).take 4 ++ ((words.drop (4 * 1)).take 4 ++ ((words.drop (4 * 2)).take 4
      ++ (words.drop (4 * 3)).take 4)) = words := by
  match words, length with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem vectors_per_block : sha256_arm_lanes.VECTORS_PER_BLOCK = ok 4#usize := by
  have four : sha256_arm_lanes.VECTORS_PER_BLOCK ⦃ count => count.val = 4 ⦄ := by
    unfold sha256_arm_lanes.VECTORS_PER_BLOCK sha256_arm_lanes.VECTOR_SIZE_BYTES sha256_arm_lanes.WORDS_PER_VECTOR
      sha256_portable.WORD_SIZE_BYTES params.SHA256_BLOCK_SIZE_BYTES
    step as ⟨ vector_size, vector_size_is ⟩
    step as ⟨ count, count_is ⟩
    simp [count_is, vector_size_is]
  obtain ⟨count, count_is, count_value⟩ := value_of_spec four
  rw [count_is]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using count_value)

/-- **The sixteen words of a block**, in four registers. -/
theorem load_block_spec (block : Array Std.U8 64#usize) :
    sha256_arm_lanes.load_block block ⦃ vectors =>
      vectors.val.flatMap Arm.words = blockWords (byteValues block.val) ⦄ := by
  unfold sha256_arm_lanes.load_block
  apply WP.spec_bind (block_words_spec block)
  intro words words_are
  have words_length : (words.val.map (·.bv)).length = 16 := by simp
  simp only [lift, bind_ok]
  apply WP.spec_bind (groups_of_four_spec _)
  rintro groups ⟨groups_length, groups_are⟩
  have same_words : (Array.to_slice words).val = words.val := by simp [Array.to_slice]
  rw [same_words] at groups_length groups_are
  have count : groups.val.length = 4 := by rw [groups_length]; simp
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
  unfold sha256_arm_lanes.load_block_loop
  apply WP.spec_mono (every_place_of_array
    (fun place _ vector => Arm.words vector = ((words.val.map (·.bv)).drop (4 * place)).take 4) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < 4#usize := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index 4#usize inside
    have group_is := List.getElem?_eq_getElem (l := groups.val) (i := index.val) (by rw [count]; exact inside)
    unfold sha256_arm_lanes.load_block_loop.body
    simp only [vectors_per_block, bind_ok, below, ↓reduceIte, slice_read _ _ _ group_is]
    apply WP.spec_bind (load_words_spec _)
    intro vector vector_is
    simp only [array_write _ _ _ vector current_is, next_is, bind_ok, WP.spec_ok]
    exact ⟨_, _, rfl, next_value, vector_is.trans (groups_are _ _ group_is)⟩
  case stop =>
    intro current index past
    have not_below : ¬ index < 4#usize := by scalar_tac
    unfold sha256_arm_lanes.load_block_loop.body
    simp only [vectors_per_block, bind_ok, not_below, ↓reduceIte, WP.spec_ok]
  intro vectors vectors_are
  obtain ⟨v0, v1, v2, v3, rfl⟩ := four_elements vectors
  have at_place (place : Nat) (small : place < 4) := vectors_are place _ (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt small)
  obtain ⟨_, at0, at0_is⟩ := at_place 0 (by omega)
  obtain ⟨_, at1, at1_is⟩ := at_place 1 (by omega)
  obtain ⟨_, at2, at2_is⟩ := at_place 2 (by omega)
  obtain ⟨_, at3, at3_is⟩ := at_place 3 (by omega)
  rw [Array.make_val] at at0 at1 at2 at3
  cases at0; cases at1; cases at2; cases at3
  have words_same : blockWords (byteValues block.val) = wordsOf words := words_are.symm
  rw [Array.make_val, words_same]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, at0_is, at1_is, at2_is, at3_is]
  exact four_fours _ words_length

/-! ## The 64 rounds of every lane -/

/-- A lane after `groups` groups of four rounds, while the schedule grows: `before` is the words already used. -/
def Extending (start : sha256_arm_lanes.LaneVectors) (groups : Nat) (lane : sha256_arm_lanes.LaneVectors) : Prop :=
  ∃ before, before.length = 4 * groups ∧ schedule (laneWords start) (4 * groups) = before ++ laneWords lane ∧
    laneHash lane = roundsFrom 0 (laneHash start) before

/-- A lane after `groups` groups of four rounds, once the schedule is whole. -/
def Finishing (start : sha256_arm_lanes.LaneVectors) (groups : Nat) (lane : sha256_arm_lanes.LaneVectors) : Prop :=
  ∃ before, before.length = 4 * groups ∧
    schedule (laneWords start) 48 = before ++ (lane.schedule.val.take (16 - groups)).flatMap Arm.words ∧
    laneHash lane = roundsFrom 0 (laneHash start) before

theorem words_length (register : Arm.Register) : (Arm.words register).length = 4 := rfl

/-- Four more rounds after those of `before`. -/
theorem rounds_after (hash : HashWords) (before : List Word) (register : Arm.Register) (groups : Nat)
    (length : before.length = 4 * groups) (inside : groups < 16) :
    roundsFrom (4 * groups) (roundsFrom 0 hash before) (Arm.words register)
      = roundsFrom 0 hash (before ++ Arm.words register) := by
  have constants_length : roundConstants.length = 64 := rfl
  rw [roundsFrom_append _ _ _ _ (by omega), Nat.zero_add, length]

theorem extending_next (start lane : sha256_arm_lanes.LaneVectors) (constants : core.core_arch.arm_shared.neon.uint32x4_t)
    (groups : Nat) (inside : groups < 12) (are : ConstantsAt (4 * groups) constants) (now : Extending start groups lane) :
    sha256_arm_lanes.four_rounds_extending_schedule lane constants ⦃ next => Extending start (groups + 1) next ⦄ := by
  obtain ⟨before, before_length, schedule_is, hash_is⟩ := now
  obtain ⟨v0, v1, v2, v3, vectors_are⟩ := four_elements lane.schedule
  apply WP.spec_mono (four_rounds_extending_schedule_spec lane constants _ (by omega) are v0 v1 v2 v3 vectors_are)
  rintro next ⟨next_hash, new, next_vectors, longer⟩
  refine ⟨before ++ Arm.words v0, by rw [List.length_append, before_length, words_length]; omega, ?_, ?_⟩
  · rw [show 4 * (groups + 1) = 4 * groups + 4 by omega, ← extended_eq_schedule, schedule_is]
    simp only [laneWords, vectors_are, next_vectors, Array.make_val, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simpa only [List.append_assoc] using longer before
  · rw [next_hash, hash_is, rounds_after _ _ _ _ before_length (by omega)]

theorem finishing_next (start lane : sha256_arm_lanes.LaneVectors) (constants : core.core_arch.arm_shared.neon.uint32x4_t)
    (groups : Nat) (after_extension : 12 ≤ groups) (inside : groups < 16) (are : ConstantsAt (4 * groups) constants)
    (now : Finishing start groups lane) :
    sha256_arm_lanes.four_rounds lane constants ⦃ next => Finishing start (groups + 1) next ⦄ := by
  obtain ⟨before, before_length, schedule_is, hash_is⟩ := now
  obtain ⟨v0, v1, v2, v3, vectors_are⟩ := four_elements lane.schedule
  apply WP.spec_mono (four_rounds_spec lane constants _ (by omega) are v0 v1 v2 v3 vectors_are)
  rintro next ⟨next_hash, next_vectors⟩
  refine ⟨before ++ Arm.words v0, by rw [List.length_append, before_length, words_length]; omega, ?_, ?_⟩
  · rw [schedule_is, vectors_are, next_vectors, Array.make_val, Array.make_val]
    rcases (by omega : groups = 12 ∨ groups = 13 ∨ groups = 14 ∨ groups = 15) with rfl | rfl | rfl | rfl <;> simp
  · rw [next_hash, hash_is, rounds_after _ _ _ _ before_length inside]

theorem finishing_of_extending (start lane : sha256_arm_lanes.LaneVectors) (now : Extending start 12 lane) :
    Finishing start 12 lane := by
  obtain ⟨before, before_length, schedule_is, hash_is⟩ := now
  have four : lane.schedule.val.length = 4 := by simp
  refine ⟨before, before_length, ?_, hash_is⟩
  rw [List.take_of_length_le (by omega)]
  exact schedule_is

/-- After the sixteen groups, the 64 rounds are done. -/
theorem finished (start lane : sha256_arm_lanes.LaneVectors) (now : Finishing start 16 lane) :
    laneHash lane = rounds (laneHash start) (schedule (laneWords start) 48) := by
  obtain ⟨before, _, schedule_is, hash_is⟩ := now
  rw [hash_is, schedule_is]
  simp [rounds, roundsFrom]

/-- Every lane now, next to the same lane at the start. -/
def EveryLane {LANES : Std.Usize} (good : sha256_arm_lanes.LaneVectors → sha256_arm_lanes.LaneVectors → Prop)
    (start now : Array sha256_arm_lanes.LaneVectors LANES) : Prop :=
  List.Forall₂ good start.val now.val

theorem everyLane_of_places {LANES : Std.Usize}
    (good : sha256_arm_lanes.LaneVectors → sha256_arm_lanes.LaneVectors → Prop)
    (start now : Array sha256_arm_lanes.LaneVectors LANES)
    (places : ∀ (place : Nat) (before : sha256_arm_lanes.LaneVectors), start.val[place]? = some before →
      ∃ after, now.val[place]? = some after ∧ good before after) : EveryLane good start now :=
  related_of_places good start.val now.val (by simp) places

/-- A change of every lane that carries what is known of it to the next step. -/
theorem everyLane_next {LANES : Std.Usize}
    {now_good next_good : sha256_arm_lanes.LaneVectors → sha256_arm_lanes.LaneVectors → Prop}
    (start now next : Array sha256_arm_lanes.LaneVectors LANES) (are : EveryLane now_good start now)
    (places : ∀ (place : Nat) (before : sha256_arm_lanes.LaneVectors), now.val[place]? = some before →
      ∃ after, next.val[place]? = some after ∧ ∀ first, now_good first before → next_good first after) :
    EveryLane next_good start next := by
  apply everyLane_of_places
  intro place first first_is
  obtain ⟨before, before_is, before_good⟩ := place_of_related are place first first_is
  obtain ⟨after, after_is, carried⟩ := places place before before_is
  exact ⟨after, after_is, carried first before_good⟩

theorem four_rounds_of_each_extending_schedules_spec {LANES : Std.Usize}
    (start now : Array sha256_arm_lanes.LaneVectors LANES) (constants : core.core_arch.arm_shared.neon.uint32x4_t) (groups : Nat)
    (inside : groups < 12) (constants_are : ConstantsAt (4 * groups) constants)
    (are : EveryLane (fun first lane => Extending first groups lane) start now) :
    sha256_arm_lanes.compress_loaded_blocks_loop0_loop0 now constants 0#usize ⦃ next =>
      EveryLane (fun first lane => Extending first (groups + 1) lane) start next ⦄ := by
  unfold sha256_arm_lanes.compress_loaded_blocks_loop0_loop0
  apply WP.spec_mono (every_place_of_array
    (fun _ before after => ∀ first, Extending first groups before → Extending first (groups + 1) after) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside_lanes current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside_lanes
    obtain ⟨changed, changed_is, _⟩ := value_of_spec (ArmLanes.four_rounds_extending_schedule_spec before constants _
      (by omega) constants_are _ _ _ _ (four_elements before.schedule).choose_spec.choose_spec.choose_spec.choose_spec)
    unfold sha256_arm_lanes.compress_loaded_blocks_loop0_loop0.body
    simp only [below, ↓reduceIte, array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, changed_is, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun first extending => ?_⟩
    have kept := extending_next first before constants groups inside constants_are extending
    rw [changed_is] at kept
    exact (WP.spec_ok _).mp kept
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.compress_loaded_blocks_loop0_loop0.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro next places
  exact everyLane_next start now next are places

theorem four_rounds_of_each_spec {LANES : Std.Usize} (start now : Array sha256_arm_lanes.LaneVectors LANES)
    (constants : core.core_arch.arm_shared.neon.uint32x4_t) (groups : Nat) (after_extension : 12 ≤ groups) (inside : groups < 16)
    (constants_are : ConstantsAt (4 * groups) constants)
    (are : EveryLane (fun first lane => Finishing first groups lane) start now) :
    sha256_arm_lanes.compress_loaded_blocks_loop1_loop0 now constants 0#usize ⦃ next =>
      EveryLane (fun first lane => Finishing first (groups + 1) lane) start next ⦄ := by
  unfold sha256_arm_lanes.compress_loaded_blocks_loop1_loop0
  apply WP.spec_mono (every_place_of_array
    (fun _ before after => ∀ first, Finishing first groups before → Finishing first (groups + 1) after) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside_lanes current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside_lanes
    obtain ⟨changed, changed_is, _⟩ := value_of_spec (ArmLanes.four_rounds_spec before constants _
      (by omega) constants_are _ _ _ _ (four_elements before.schedule).choose_spec.choose_spec.choose_spec.choose_spec)
    unfold sha256_arm_lanes.compress_loaded_blocks_loop1_loop0.body
    simp only [below, ↓reduceIte, array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, changed_is, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun first finishing => ?_⟩
    have kept := finishing_next first before constants groups after_extension inside constants_are finishing
    rw [changed_is] at kept
    exact (WP.spec_ok _).mp kept
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.compress_loaded_blocks_loop1_loop0.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro next places
  exact everyLane_next start now next are places

/-- Step 4 of the standard, on every lane. -/
theorem add_lanes_before_block_spec {LANES : Std.Usize} (now before_block : Array sha256_arm_lanes.LaneVectors LANES) :
    sha256_arm_lanes.compress_loaded_blocks_loop2 now before_block 0#usize ⦃ result =>
      ∀ (place : Nat) (lane first : sha256_arm_lanes.LaneVectors), now.val[place]? = some lane →
        before_block.val[place]? = some first →
        ∃ after, result.val[place]? = some after ∧ laneHash after = added (laneHash first) (laneHash lane) ⦄ := by
  unfold sha256_arm_lanes.compress_loaded_blocks_loop2
  apply WP.spec_mono (every_place_of_array
    (fun place lane after => ∀ first, before_block.val[place]? = some first →
      laneHash after = added (laneHash first) (laneHash lane)) _ _ ?turn ?stop)
  case turn =>
    intro current index lane inside_lanes current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside_lanes
    obtain ⟨lane_before, first_is⟩ : ∃ lane_before, before_block.val[index.val]? = some lane_before :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside_lanes)⟩
    unfold sha256_arm_lanes.compress_loaded_blocks_loop2.body
    have again : (Aeneas.Std.Array.set current index { lane with abcd := Arm.addWords lane.abcd lane_before.abcd }).val[index.val]?
        = some { lane with abcd := Arm.addWords lane.abcd lane_before.abcd } := by
      rw [Array.set_val_eq, List.getElem?_set_self (by simpa using inside_lanes)]
    simp only [below, ↓reduceIte, array_read _ _ _ current_is, array_read_mut _ _ _ current_is, array_read _ _ _ first_is,
      bind_ok, uncurry_apply_pair, core.core_arch.arm_shared.neon.generated.vaddq_u32, array_read _ _ _ again,
      array_read_mut _ _ _ again, next_is, WP.spec_ok]
    refine ⟨{ lane with
      abcd := Arm.addWords lane.abcd lane_before.abcd, efgh := Arm.addWords lane.efgh lane_before.efgh },
      _, ?_, next_value, fun first there => ?_⟩
    · congr 2
      apply Aeneas.Std.Array.ext
      simp only [Array.set_val_eq, List.set_set]
    rw [first_is] at there
    cases there
    have abcd := Arm.words_addWords lane.abcd lane_before.abcd
    have efgh := Arm.words_addWords lane.efgh lane_before.efgh
    simp only [Arm.words, List.cons.injEq, and_true] at abcd efgh
    simp only [laneHash, Arm.hashOf, added, abcd.1, abcd.2.1, abcd.2.2.1, abcd.2.2.2, efgh.1, efgh.2.1, efgh.2.2.1,
      efgh.2.2.2]
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.compress_loaded_blocks_loop2.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro result places place lane first lane_is first_is
  obtain ⟨after, after_is, sums⟩ := places place lane lane_is
  exact ⟨after, after_is, sums first first_is⟩

/-! ## The compression of the blocks that the lanes hold -/

/-- `after` holds the compression, into the state of `first`, of the block that `first` holds. -/
def Compressed (first after : sha256_arm_lanes.LaneVectors) : Prop :=
  laneHash after = compress (laneHash first) (laneWords first)

/-- The constants by fours: the sixteen groups of rounds. -/
def GroupsOfConstants (groups : Slice (Array Std.U32 4#usize)) : Prop :=
  groups.val.length = 16 ∧ ∀ (place : Nat) (group : Array Std.U32 4#usize), groups.val[place]? = some group →
    wordsOf group = (roundConstants.drop (4 * place)).take 4

theorem constants_by_fours :
    arm_vectors.whole_chunks 4#usize (Array.to_slice sha256_portable.ROUND_CONSTANTS) ⦃ groups =>
      GroupsOfConstants groups ⦄ := by
  have same_slice : (Array.to_slice sha256_portable.ROUND_CONSTANTS).val = sha256_portable.ROUND_CONSTANTS.val := by
    simp [Array.to_slice]
  have same : sha256_portable.ROUND_CONSTANTS.val.map (·.bv) = roundConstants := by
    unfold sha256_portable.ROUND_CONSTANTS; rfl
  apply WP.spec_mono (groups_of_four_spec _)
  rintro groups ⟨groups_length, groups_are⟩
  rw [same_slice] at groups_length groups_are
  rw [same] at groups_are
  exact ⟨by rw [groups_length]; simp, groups_are⟩

theorem extending_loop_spec {LANES : Std.Usize} (start : Array sha256_arm_lanes.LaneVectors LANES)
    (groups : Slice (Array Std.U32 4#usize)) (constants_are : GroupsOfConstants groups) :
    sha256_arm_lanes.compress_loaded_blocks_loop0 start groups 0#usize ⦃ result =>
      result.2.val = 12 ∧ EveryLane (fun first lane => Extending first 12 lane) start result.1 ⦄ := by
  have twelve : sha256_arm_lanes.SCHEDULE_EXTENSION_GROUPS.val = 12 := by
    simp [sha256_arm_lanes.SCHEDULE_EXTENSION_GROUPS]
  unfold sha256_arm_lanes.compress_loaded_blocks_loop0
  apply loop.spec_decr_nat (fun current => 12 - current.2.val) (fun current => current.2.val ≤ 12 ∧
    EveryLane (fun first lane => Extending first current.2.val lane) start current.1)
  · rintro ⟨current, group⟩ ⟨at_most, are⟩
    dsimp only at at_most are ⊢
    unfold sha256_arm_lanes.compress_loaded_blocks_loop0.body
    split
    · rename_i below
      have inside : group.val < 12 := by rw [← twelve]; scalar_tac
      have group_is := List.getElem?_eq_getElem (l := groups.val) (i := group.val) (by rw [constants_are.1]; omega)
      simp only [slice_read _ _ _ group_is, bind_ok]
      apply WP.spec_bind (load_words_spec _)
      intro constants constants_value
      apply WP.spec_bind (four_rounds_of_each_extending_schedules_spec start current constants _ inside
        (constants_value.trans (constants_are.2 _ _ group_is)) are)
      intro next next_are
      obtain ⟨following, following_is, following_value⟩ := next_index group
        sha256_arm_lanes.SCHEDULE_EXTENSION_GROUPS (by rw [twelve]; exact inside)
      simp only [following_is, bind_ok, WP.spec_ok, following_value]
      exact ⟨⟨by omega, next_are⟩, by omega⟩
    · rename_i not_below
      have finished_now : group.val = 12 := by
        have : ¬ group.val < 12 := by rw [← twelve]; scalar_tac
        omega
      simp only [WP.spec_ok]
      rw [finished_now] at are
      exact ⟨finished_now, are⟩
  · refine ⟨by simp, everyLane_of_places _ _ _ fun place before there => ⟨before, there, [], rfl, ?_, ?_⟩⟩
    · simp [schedule]
    · rw [roundsFrom_none]

theorem finishing_loop_spec {LANES : Std.Usize} (start now : Array sha256_arm_lanes.LaneVectors LANES)
    (groups : Slice (Array Std.U32 4#usize)) (constants_are : GroupsOfConstants groups) (from_group : Std.Usize)
    (twelve : from_group.val = 12) (are : EveryLane (fun first lane => Finishing first 12 lane) start now) :
    sha256_arm_lanes.compress_loaded_blocks_loop1 now groups from_group ⦃ result =>
      EveryLane (fun first lane => Finishing first 16 lane) start result ⦄ := by
  have sixteen : (Slice.len groups).val = 16 := by rw [Slice.len_val]; exact constants_are.1
  unfold sha256_arm_lanes.compress_loaded_blocks_loop1
  apply loop.spec_decr_nat (fun current => 16 - current.2.val) (fun current => 12 ≤ current.2.val ∧ current.2.val ≤ 16 ∧
    EveryLane (fun first lane => Finishing first current.2.val lane) start current.1)
  · rintro ⟨current, group⟩ ⟨at_least, at_most, now_are⟩
    dsimp only at at_least at_most now_are ⊢
    unfold sha256_arm_lanes.compress_loaded_blocks_loop1.body
    dsimp only
    split
    · rename_i below
      have inside : group.val < 16 := by rw [← sixteen]; scalar_tac
      have group_is := List.getElem?_eq_getElem (l := groups.val) (i := group.val) (by rw [constants_are.1]; omega)
      simp only [slice_read _ _ _ group_is, bind_ok]
      apply WP.spec_bind (load_words_spec _)
      intro constants constants_value
      apply WP.spec_bind (four_rounds_of_each_spec start current constants _ at_least inside
        (constants_value.trans (constants_are.2 _ _ group_is)) now_are)
      intro next next_are
      obtain ⟨following, following_is, following_value⟩ := next_index group (Slice.len groups)
        (by rw [sixteen]; exact inside)
      simp only [following_is, bind_ok, WP.spec_ok, following_value]
      exact ⟨⟨by omega, by omega, next_are⟩, by omega⟩
    · rename_i not_below
      have finished_now : group.val = 16 := by
        have : ¬ group.val < 16 := by rw [← sixteen]; scalar_tac
        omega
      simp only [WP.spec_ok]
      rw [finished_now] at now_are
      exact now_are
  · dsimp only
    rw [twelve]
    exact ⟨by omega, by omega, are⟩

/-- **Every lane compresses the block that it holds**, whatever the number of lanes. -/
theorem compress_loaded_blocks_spec {LANES : Std.Usize} (lanes : Array sha256_arm_lanes.LaneVectors LANES) :
    sha256_arm_lanes.compress_loaded_blocks lanes ⦃ result => EveryLane Compressed lanes result ⦄ := by
  unfold sha256_arm_lanes.compress_loaded_blocks
  simp only [lift, bind_ok]
  apply WP.spec_bind constants_by_fours
  intro groups constants_are
  apply WP.spec_bind (extending_loop_spec lanes groups constants_are)
  rintro ⟨extended_lanes, group⟩ ⟨group_is, extended_are⟩
  simp only [uncurry_apply_pair]
  dsimp only at group_is extended_are
  apply WP.spec_bind (finishing_loop_spec lanes extended_lanes groups constants_are group group_is
    (List.Forall₂.imp (fun _ _ now => finishing_of_extending _ _ now) extended_are))
  intro rounded rounded_are
  apply WP.spec_mono (add_lanes_before_block_spec rounded lanes)
  intro result sums
  apply everyLane_of_places
  intro place first first_is
  obtain ⟨lane, lane_is, lane_finished⟩ := place_of_related rounded_are place first first_is
  obtain ⟨after, after_is, sum_is⟩ := sums place lane first lane_is first_is
  refine ⟨after, after_is, ?_⟩
  rw [Compressed, sum_is, finished first lane lane_finished]
  rfl

/-! ## States and blocks, in and out of the lanes -/

theorem empty_is : ∃ lane, sha256_arm_lanes.LaneVectors.empty = ok lane := by
  unfold sha256_arm_lanes.LaneVectors.empty
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
  exact ⟨_, rfl⟩

theorem load_states_spec {LANES : Std.Usize} (states : Array (Array Std.U32 8#usize) LANES) :
    sha256_arm_lanes.load_states states ⦃ lanes => ∀ (place : Nat) (state : Array Std.U32 8#usize),
      states.val[place]? = some state → ∃ lane, lanes.val[place]? = some lane ∧ laneHash lane = hashWordsOf state ⦄ := by
  obtain ⟨empty, empty_lane⟩ := empty_is
  unfold sha256_arm_lanes.load_states sha256_arm_lanes.load_states_loop
  simp only [empty_lane, bind_ok]
  apply WP.spec_mono (every_place_of_array
    (fun place _ lane => ∀ state, states.val[place]? = some state → laneHash lane = hashWordsOf state) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside
    obtain ⟨state, state_there⟩ : ∃ state, states.val[index.val]? = some state :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩
    unfold sha256_arm_lanes.load_states_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ state_there, bind_ok]
    apply WP.spec_bind (load_state_spec state)
    rintro ⟨abcd, efgh⟩ state_is
    simp only [uncurry_apply_pair, array_read_mut _ _ _ current_is, bind_ok]
    have current_inside : index.val < current.val.length := by simpa using inside
    have again : (Aeneas.Std.Array.set current index { before with abcd := abcd }).val[index.val]?
        = some { before with abcd := abcd } := by
      rw [Array.set_val_eq, List.getElem?_set_self current_inside]
    simp only [array_read_mut _ _ _ again, next_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨{ before with abcd := abcd, efgh := efgh }, _, ?_, next_value, fun other other_is => ?_⟩
    · congr 2
      apply Aeneas.Std.Array.ext
      simp only [Array.set_val_eq, List.set_set]
    · rw [state_there] at other_is
      cases other_is
      exact state_is
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.load_states_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro lanes lanes_are place state state_is
  have inside : place < LANES.val := by simpa using (List.getElem?_eq_some_iff.mp state_is).1
  obtain ⟨lane, lane_is, lane_hash⟩ := lanes_are place empty (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
  exact ⟨lane, lane_is, lane_hash state state_is⟩

theorem load_blocks_spec {LANES : Std.Usize} (lanes : Array sha256_arm_lanes.LaneVectors LANES)
    (blocks : Array (Array Std.U8 64#usize) LANES) :
    sha256_arm_lanes.load_blocks lanes blocks ⦃ loaded => ∀ (place : Nat) (before : sha256_arm_lanes.LaneVectors),
      lanes.val[place]? = some before → ∃ lane, loaded.val[place]? = some lane ∧ laneHash lane = laneHash before ∧
        ∀ block, blocks.val[place]? = some block → laneWords lane = blockWords (byteValues block.val) ⦄ := by
  unfold sha256_arm_lanes.load_blocks sha256_arm_lanes.load_blocks_loop
  apply every_place_of_array (fun place before lane => laneHash lane = laneHash before ∧
    ∀ block, blocks.val[place]? = some block → laneWords lane = blockWords (byteValues block.val)) _ _ ?turn ?stop
  case turn =>
    intro current index before inside current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside
    obtain ⟨block, block_there⟩ : ∃ block, blocks.val[index.val]? = some block :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩
    unfold sha256_arm_lanes.load_blocks_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ block_there, bind_ok]
    apply WP.spec_bind (load_block_spec block)
    intro vectors vectors_are
    simp only [array_read_mut _ _ _ current_is, next_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, rfl, fun other other_is => ?_⟩
    rw [block_there] at other_is
    cases other_is
    exact vectors_are
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.load_blocks_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]

theorem store_states_spec {LANES : Std.Usize} (lanes : Array sha256_arm_lanes.LaneVectors LANES)
    (states : Array (Array Std.U32 8#usize) LANES) :
    sha256_arm_lanes.store_states lanes states ⦃ stored => ∀ (place : Nat) (lane : sha256_arm_lanes.LaneVectors),
      lanes.val[place]? = some lane → ∃ state, stored.val[place]? = some state ∧ hashWordsOf state = laneHash lane ⦄ := by
  unfold sha256_arm_lanes.store_states sha256_arm_lanes.store_states_loop
  apply WP.spec_mono (every_place_of_array
    (fun place _ state => ∀ lane, lanes.val[place]? = some lane → hashWordsOf state = laneHash lane) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside
    obtain ⟨lane, lane_there⟩ : ∃ lane, lanes.val[index.val]? = some lane :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩
    unfold sha256_arm_lanes.store_states_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ lane_there, bind_ok]
    apply WP.spec_bind (store_state_spec lane)
    intro state state_is
    simp only [array_write _ _ _ state current_is, next_is, bind_ok, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun other other_is => ?_⟩
    rw [lane_there] at other_is
    cases other_is
    exact state_is
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_arm_lanes.store_states_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro stored stored_are place lane lane_is
  have inside : place < LANES.val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
  obtain ⟨state, state_is, state_hash⟩ := stored_are place _ (List.getElem?_eq_getElem (by simpa using inside))
  exact ⟨state, state_is, state_hash lane lane_is⟩

/-! ## Every lane, every block -/

/-- One block for each lane. -/
abbrev BlockGroup (LANES : Std.Usize) : Type := Array (Array Std.U8 64#usize) LANES

/-- The message of a lane: its block in each group, one after the other. -/
def messageOfLane {LANES : Std.Usize} (groups : List (BlockGroup LANES)) (lane : Fin LANES.val) :
    List Nat :=
  groups.flatMap fun group => byteValues (group.val[lane.val]'(by simp)).val

theorem messageOfLane_length {LANES : Std.Usize} (groups : List (BlockGroup LANES))
    (lane : Fin LANES.val) : (messageOfLane groups lane).length % 64 = 0 := by
  induction groups with
  | nil => rfl
  | cons group groups induction_hypothesis =>
    rw [messageOfLane, List.flatMap_cons, List.length_append, byteValues_length]
    have block_length : ((group.val[lane.val]'(by simp)).val).length = 64 := by simp
    have rest : ((groups.flatMap fun group => byteValues (group.val[lane.val]'(by simp)).val)).length % 64 = 0 :=
      induction_hypothesis
    omega

theorem messageOfLane_next {LANES : Std.Usize} (groups : List (BlockGroup LANES))
    (group : BlockGroup LANES) (lane : Fin LANES.val) :
    messageOfLane (groups ++ [group]) lane
      = messageOfLane groups lane ++ byteValues (group.val[lane.val]'(by simp)).val := by
  simp only [messageOfLane, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- One more block after whole blocks. -/
theorem hashBlocks_one_more (start : HashWords) (before block : List Nat) (whole : before.length % 64 = 0)
    (length : block.length = 64) :
    hashBlocks start (before ++ block) = compress (hashBlocks start before) (blockWords block) := by
  rw [hashBlocks_append _ _ _ whole, hashBlocks_block _ _ length]

theorem compress_groups_spec {LANES : Std.Usize} (states : Array (Array Std.U32 8#usize) LANES)
    (groups : Slice (BlockGroup LANES)) (lanes : Array sha256_arm_lanes.LaneVectors LANES)
    (loaded : ∀ lane : Fin LANES.val, laneHash (lanes.val[lane.val]'(by simp)) = hashWordsOf (states.val[lane.val]'(by simp))) :
    sha256_arm_lanes.compress_lanes_with_instructions_loop groups lanes 0#usize ⦃ after =>
      ∀ lane : Fin LANES.val, laneHash (after.val[lane.val]'(by simp))
        = hashBlocks (hashWordsOf (states.val[lane.val]'(by simp))) (messageOfLane groups.val lane) ⦄ := by
  have length_is : (Slice.len groups).val = groups.val.length := Slice.len_val groups
  unfold sha256_arm_lanes.compress_lanes_with_instructions_loop
  apply loop.spec_decr_nat (fun current => groups.val.length - current.2.val)
    (fun current => current.2.val ≤ groups.val.length ∧
      ∀ lane : Fin LANES.val, laneHash (current.1.val[lane.val]'(by simp))
        = hashBlocks (hashWordsOf (states.val[lane.val]'(by simp))) (messageOfLane (groups.val.take current.2.val) lane))
  · rintro ⟨current, done⟩ ⟨at_most, hashes_are⟩
    dsimp only at at_most hashes_are ⊢
    unfold sha256_arm_lanes.compress_lanes_with_instructions_loop.body
    dsimp only
    by_cases inside : done.val < groups.val.length
    · have below : done < Slice.len groups := by scalar_tac
      obtain ⟨next, next_is, next_value⟩ := next_index done _ (by rw [length_is]; exact inside)
      simp only [below, ↓reduceIte, slice_read _ _ _ (List.getElem?_eq_getElem inside), bind_ok]
      apply WP.spec_bind (load_blocks_spec current _)
      intro filled filled_are
      apply WP.spec_bind (compress_loaded_blocks_spec filled)
      intro compressed compressed_are
      simp only [next_is, bind_ok, WP.spec_ok, next_value]
      refine ⟨⟨by omega, fun lane => ?_⟩, by omega⟩
      have current_is : current.val[lane.val]? = some (current.val[lane.val]'(by simp)) := List.getElem?_eq_getElem _
      obtain ⟨full, full_is, full_hash, full_words⟩ := filled_are lane.val _ current_is
      obtain ⟨after, after_is, after_hash⟩ := place_of_related compressed_are lane.val full full_is
      have taken : groups.val.take (done.val + 1) = groups.val.take done.val ++ [groups.val[done.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem inside]; rfl
      rw [(List.getElem?_eq_some_iff.mp after_is).2, after_hash, full_hash, hashes_are lane, taken, messageOfLane_next,
        full_words _ (List.getElem?_eq_getElem (by simp)), hashBlocks_one_more _ _ _ (messageOfLane_length _ lane)
          (by rw [byteValues_length]; simp)]
      rfl
    · have not_below : ¬ done < Slice.len groups := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      intro lane
      rw [hashes_are lane, List.take_of_length_le (by omega)]
  · refine ⟨by simp, fun lane => ?_⟩
    rw [loaded lane]
    simp [messageOfLane, hashBlocks, pieces]

/-- **The engine on the SHA-2 instructions of 64-bit Arm processors computes SHA-256**: for every number of lanes that the crate allows,
every state and every block, each lane ends with the compression of FIPS 180-4 of its blocks, one after the other, into
its state. -/
theorem compress_lanes_spec {LANES : Std.Usize} (instructions : sha256_arm_lanes.ArmSha2Lanes)
    (states : Array (Array Std.U32 8#usize) LANES) (groups : Slice (BlockGroup LANES))
    (at_least_one : 1 ≤ LANES.val) (at_most_four : LANES.val ≤ 4) :
    sha256_arm_lanes.ArmSha2Lanes.compress_lanes instructions states groups ⦃ after =>
      ∀ lane : Fin LANES.val, hashWordsOf (after.val[lane.val]'(by simp))
        = hashBlocks (hashWordsOf (states.val[lane.val]'(by simp))) (messageOfLane groups.val lane) ⦄ := by
  have four : engine.MAX_LANES.val = 4 := by simp [engine.MAX_LANES]
  have enough : LANES ≥ 1#usize := by scalar_tac
  have few : LANES ≤ engine.MAX_LANES := by scalar_tac
  unfold sha256_arm_lanes.ArmSha2Lanes.compress_lanes sha256_arm_lanes.compress_lanes_with_instructions
  simp only [massert, enough, few, ↓reduceIte, bind_ok]
  apply WP.spec_bind (load_states_spec states)
  intro lanes loaded
  apply WP.spec_bind (compress_groups_spec states groups lanes (fun lane => by
    obtain ⟨found, found_is, found_hash⟩ := loaded lane.val _ (List.getElem?_eq_getElem (by simp))
    rw [(List.getElem?_eq_some_iff.mp found_is).2, found_hash]))
  intro compressed compressed_are
  apply WP.spec_mono (store_states_spec compressed states)
  intro stored stored_are lane
  obtain ⟨state, state_is, state_hash⟩ := stored_are lane.val _ (List.getElem?_eq_getElem (by simp))
  rw [(List.getElem?_eq_some_iff.mp state_is).2, state_hash, compressed_are lane]

end ShrincsProofs.Rust.ArmLanes
