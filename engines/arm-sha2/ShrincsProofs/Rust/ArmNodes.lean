/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The hashes of one block under the start of an address (`Head` of `src/arm_hashes.rs`), as Aeneas translated it: the four
first rounds are done once for all the hashes whose address starts the same way.
-/
import ShrincsProofs.Rust.ArmMessages
import ShrincsProofs.Rust.Tails

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues
open ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.ArmMessages
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Tails
open ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmNodes

open bitcoin2050_shrincs

/-! ## The start that hashes share -/

/-- A head: the state it starts from, the first sixteen bytes of its blocks, and the rounds 0 to 3 of each of them. -/
structure HeadOf (start : HashWords) (first : List Nat) (head : arm_hashes.Head) : Prop where
  start_is : Arm.hashOf head.start.abcd head.start.efgh = start
  words_are : registerBytes head.words = first
  rounds_are : ∀ block : List Word, block.length = 16 → block.take 4 = Arm.words head.words →
    Arm.hashOf head.abcd head.efgh = after start block 4

/-- The first four words of a block, in a register. -/
theorem holds_first (block : List Word) (length : block.length = 16) (register : Arm.Register)
    (first : block.take 4 = Arm.words register) : Holds block 0 register := by
  intro place small
  have read : (block.take 4)[place]? = block[place]? := by rw [List.getElem?_take, ite_eq_left small]
  rw [wordAt_first _ _ (by omega), Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, ← read, first]
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem head_spec (self : arm_hashes.Start) (start : HashWords) (start_is : Arm.hashOf self.abcd self.efgh = start)
    (hashAddress : address.Address) :
    arm_hashes.Start.head self hashAddress ⦃ head => HeadOf start ((addressValues hashAddress).take 16) head ⦄ := by
  unfold arm_hashes.Start.head
  apply WP.spec_bind (first_words_spec hashAddress)
  intro words words_are
  apply WP.spec_bind (round_constants_spec 0#usize (by simp))
  intro constants constants_are
  simp only [arm_vectors.sum, core.core_arch.arm_shared.neon.generated.vaddq_u32,
    core.core_arch.arm_shared.neon.generated.vsha256hq_u32, core.core_arch.arm_shared.neon.generated.vsha256h2q_u32,
    bind_ok, WP.spec_ok]
  exact ⟨start_is, words_are, fun block length first =>
    four_more_rounds start block 0 _ _ _ _ start_is (holds_first block length _ first) constants_are⟩

theorem words_take (registers : Array Arm.Register 4#usize) (first : Arm.Register)
    (first_is : registers.val[0]? = some first) : (registers.val.flatMap Arm.words).take 4 = Arm.words first := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements registers
  rw [Array.make_val] at first_is ⊢
  cases first_is
  rfl

theorem block_length (registers : Array Arm.Register 4#usize) : (registers.val.flatMap Arm.words).length = 16 := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements registers
  rw [Array.make_val]
  rfl

/-- A lane that starts after the head, with the whole of its block. -/
theorem running_after_head (start : HashWords) (bytes : List Nat) (head : arm_hashes.Head) (good : HeadOf start bytes head)
    (registers : Array Arm.Register 4#usize) (first_is : registers.val[0]? = some head.words) :
    Running start (registers.val.flatMap Arm.words) 1 0 { abcd := head.abcd, efgh := head.efgh, words := registers } := by
  refine ⟨good.rounds_are _ (block_length registers) (words_take registers _ first_is), fun group _ small => ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  exact holds_of_block registers group (by omega)

/-! ## The rounds 4 to 15 -/

theorem finish_from_round_8_spec {COUNT : Std.Usize} (self : arm_hashes.Start) (lanes : Array arm_hashes.Lane COUNT)
    (start : HashWords) (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Nat → List Word)
    (lengths : ∀ place, place < COUNT.val → (blocks place).length = 16)
    (running : AllRunning (fun _ => start) blocks 2 2 lanes) :
    arm_hashes.Start.finish_from_round_8 self lanes ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → Hashed start (blocks place) output ⦄ := by
  unfold arm_hashes.Start.finish_from_round_8
  apply WP.spec_bind (extending_rounds_spec 2#usize lanes 2#usize _ blocks (by simp) lengths (by simp) running)
  intro lanes1 running1
  apply WP.spec_bind (extending_rounds_spec 3#usize lanes1 3#usize _ blocks (by simp) lengths (by simp) running1)
  intro lanes2 running2
  exact finish_from_round_16_spec self lanes2 start start_is blocks lengths running2

theorem finish_from_round_4_spec {COUNT : Std.Usize} (self : arm_hashes.Start) (lanes : Array arm_hashes.Lane COUNT)
    (start : HashWords) (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Nat → List Word)
    (lengths : ∀ place, place < COUNT.val → (blocks place).length = 16)
    (running : AllRunning (fun _ => start) blocks 1 0 lanes) :
    arm_hashes.Start.finish_from_round_4 self lanes ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → Hashed start (blocks place) output ⦄ := by
  unfold arm_hashes.Start.finish_from_round_4 arm_hashes.Start.finish_from_round_4_loop
  apply WP.spec_bind (every_place_of_array (fun place before lane =>
    Running start (blocks place) 1 0 before → Running start (blocks place) 1 1 lane) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside
    obtain ⟨changed, changed_is⟩ := extend_words_returns 0#usize (by simp) before
    unfold arm_hashes.Start.finish_from_round_4_loop.body
    simp only [below, ↓reduceIte, array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, changed_is, next_is,
      WP.spec_ok]
    exact ⟨_, _, rfl, next_value, value_under changed_is fun now =>
      extend_words_spec 0#usize before _ _ (lengths _ inside) _ _ (by simp) (by omega) now⟩
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.Start.finish_from_round_4_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro lanes1 places
  have running1 : AllRunning (fun _ => start) blocks 1 1 lanes1 := all_running_next running places
  apply WP.spec_bind (extending_rounds_spec 1#usize lanes1 1#usize _ blocks (by simp) lengths (by simp) running1)
  intro lanes2 running2
  exact finish_from_round_8_spec self lanes2 start start_is blocks lengths running2

/-! ## The padding, in registers -/

/-- The length, added to words whose last one is zero. -/
theorem registerBytes_with_length (words length : Arm.Register) (front : List Nat) (bits : Nat) (small : bits < 2 ^ 32)
    (front_length : front.length = 12) (words_are : registerBytes words = front ++ List.replicate 4 0)
    (length_is : Arm.words length = [0, 0, 0, BitVec.ofNat 32 bits]) :
    registerBytes (Arm.addWords words length) = front ++ bigEndian 4 bits := by
  simp only [Arm.words, List.cons.injEq, and_true] at length_is
  obtain ⟨l0, l1, l2, l3⟩ := length_is
  have cut : registerBytes words = (bigEndian 4 (Arm.word words 0).toNat ++ bigEndian 4 (Arm.word words 1).toNat
      ++ bigEndian 4 (Arm.word words 2).toNat) ++ bigEndian 4 (Arm.word words 3).toNat := by
    simp [registerBytes, wordBytes, Arm.words]
  rw [cut] at words_are
  obtain ⟨front_is, last_is⟩ := List.append_inj words_are (by simp [bigEndian_length, front_length])
  have last_zero : Arm.word words 3 = 0 := by
    have := congrArg wordOfBytes last_is
    rw [words_of_bytes] at this
    rw [this]; rfl
  rw [registerBytes, Arm.words_addWords, l0, l1, l2, l3, last_zero, ← front_is]
  have whole : bits % 4294967296 = bits := Nat.mod_eq_of_lt small
  simp [wordBytes, whole]

/-- A lane after the head, whose registers hold this message. -/
def Loaded (head : arm_hashes.Head) (tail : List Nat) (lane : arm_hashes.Lane) : Prop :=
  lane.abcd = head.abcd ∧ lane.efgh = head.efgh ∧ lane.words.val[0]? = some head.words ∧
    lane.words.val.flatMap registerBytes = paddedTail tail

/-- Lanes that hold their message give its hash. -/
theorem loaded_lanes_spec {COUNT : Std.Usize} (self : arm_hashes.Head) (start : HashWords) (first : List Nat)
    (good : HeadOf start first self) (lanes : Array arm_hashes.Lane COUNT) (tails : Nat → List Nat)
    (loaded : ∀ place lane, lanes.val[place]? = some lane → Loaded self (tails place) lane) :
    arm_hashes.Start.finish_from_round_4 self.start lanes ⦃ outputs => ∀ place output,
      outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  have words_are (place : Nat) (lane : arm_hashes.Lane) (lane_is : lanes.val[place]? = some lane) :
      lane.words.val.flatMap Arm.words = blockWords (paddedTail (tails place)) := by
    rw [← (loaded place lane lane_is).2.2.2, words_of_registers _ (by simp)]
  have there (place : Nat) (inside : place < COUNT.val) := List.getElem?_eq_getElem (l := lanes.val) (i := place)
    (by simpa using inside)
  apply WP.spec_mono (finish_from_round_4_spec self.start lanes start good.start_is
    (fun place => blockWords (paddedTail (tails place))) (fun place inside => by
      rw [← words_are place _ (there place inside)]; exact block_length _) (fun place lane lane_is => by
      obtain ⟨abcd_is, efgh_is, first_is, _⟩ := loaded place lane lane_is
      have running := running_after_head start first self good lane.words first_is
      rw [words_are place lane lane_is, ← abcd_is, ← efgh_is] at running
      exact running))
  intro outputs outputs_are place output output_is
  rw [bytes_of_hashed _ _ _ (outputs_are place output output_is), tailHash]

theorem lane_after_spec (head : arm_hashes.Head) :
    arm_hashes.Lane.after head ⦃ lane => lane.abcd = head.abcd ∧ lane.efgh = head.efgh ⦄ := by
  unfold arm_hashes.Lane.after
  simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok, WP.spec_ok, and_self]

/-- **`H` on several pairs at once**, each with the end of its address. -/
theorem hash_pairs_spec {COUNT : Std.Usize} (self : arm_hashes.Head) (start : HashWords) (first : List Nat)
    (good : HeadOf start first self) (first_length : first.length = 16)
    (ends : Array Arm.Register COUNT) (pairs : Array (Array Arm.Register 2#usize) COUNT) (tails : Nat → List Nat)
    (tails_are : ∀ (place : Nat) (ending left right : Arm.Register), ends.val[place]? = some ending →
      pairs.val[place]? = some (Array.make 2#usize [left, right]) → tails place
        = first ++ (halfBytes ending).drop 10 ++ (registerBytes left ++ registerBytes right)) :
    arm_hashes.Head.hash_pairs self ends pairs ⦃ outputs => ∀ place output,
      outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  unfold arm_hashes.Head.hash_pairs
  step as ⟨ both, both_is ⟩
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 54 := by omega
  apply WP.spec_bind (length_words_spec tail (by omega))
  intro length length_is
  rw [tail_value] at length_is
  apply WP.spec_bind (lane_after_spec self)
  rintro empty ⟨empty_abcd, empty_efgh⟩
  unfold arm_hashes.Head.hash_pairs_loop
  apply WP.spec_bind (every_place_giving (fun place before lane => before = empty → Loaded self (tails place) lane)
    _ (fun lanes => (self, lanes)) _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside
    have ending_is := List.getElem?_eq_getElem (l := ends.val) (i := index.val) (by simpa using inside)
    have pair_is := List.getElem?_eq_getElem (l := pairs.val) (i := index.val) (by simpa using inside)
    obtain ⟨left, right, pair_made⟩ := two_elements (pairs.val[index.val]'(by simpa using inside))
    rw [pair_made] at pair_is
    unfold arm_hashes.Head.hash_pairs_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ pair_is, array_read _ _ _ ending_is, bind_ok,
      read_place [left, right] _ 0#usize left rfl, read_place [left, right] _ 1#usize right rfl]
    apply WP.spec_bind (halves_of_spec left); intro leftHalves left_is
    apply WP.spec_bind (halves_of_spec right); intro rightHalves right_is
    simp only [read_place [leftHalves, rightHalves] _ 0#usize leftHalves rfl,
      read_place [leftHalves, rightHalves] _ 1#usize rightHalves rfl, bind_ok]
    apply WP.spec_bind (joined_spec _ leftHalves); intro words4 words4_are
    apply WP.spec_bind (joined_spec leftHalves rightHalves); intro words8 words8_are
    apply WP.spec_bind padding_start_spec; intro padding padding_is
    apply WP.spec_bind (joined_spec rightHalves padding); intro words12 words12_are
    simp only [arm_vectors.sum, core.core_arch.arm_shared.neon.generated.vaddq_u32, array_read_mut _ _ _ current_is,
      bind_ok, uncurry_apply_pair, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, ?_⟩
    rintro rfl
    refine ⟨empty_abcd, empty_efgh, rfl, ?_⟩
    have register_length (register : Arm.Register) : (registerBytes register).length = 16 := by
      simp [registerBytes, wordBytes, Arm.words, bigEndian_length]
    have half_length (register : Arm.Register) : (halfBytes register).length = 16 := by
      simp [halfBytes, bigEndian_length]
    have last : registerBytes (Arm.addWords words12 length)
        = (registerBytes right).drop 10 ++ 0x80 :: List.replicate 5 0 ++ bigEndian 4 (8 * (64 + 54)) := by
      apply registerBytes_with_length _ _ _ _ (by decide) (by simp [register_length]) _ length_is
      rw [words12_are, right_is, padding_is]
      simp [List.replicate_succ]
    rw [tails_are index.val _ left right ending_is pair_is, pair_block _ _ _ _ first_length (by simp [half_length])
      (register_length left) (register_length right), Array.make_val]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, good.words_are, words4_are, words8_are, last, left_is,
      right_is]
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.Head.hash_pairs_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro _ ⟨lanes, rfl, lanes_are⟩
  simp only [uncurry_apply_pair]
  apply loaded_lanes_spec self start first good lanes tails
  intro place lane lane_is
  have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
  obtain ⟨other, other_is, loaded⟩ := lanes_are place empty (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
  rw [lane_is] at other_is
  cases other_is
  exact loaded rfl

/-- **`F` on a few values**, each with the end of its address. -/
theorem hash_values_spec {COUNT : Std.Usize} (self : arm_hashes.Head) (start : HashWords) (first : List Nat)
    (good : HeadOf start first self) (first_length : first.length = 16)
    (ends values : Array Arm.Register COUNT) (tails : Nat → List Nat)
    (tails_are : ∀ (place : Nat) (ending value : Arm.Register), ends.val[place]? = some ending →
      values.val[place]? = some value → tails place = first ++ (halfBytes ending).drop 10 ++ registerBytes value) :
    arm_hashes.Head.hash_values self ends values ⦃ outputs => ∀ place output,
      outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  unfold arm_hashes.Head.hash_values
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 38 := by omega
  apply WP.spec_bind (length_words_spec tail (by omega))
  intro words12 words12_are
  rw [tail_value] at words12_are
  apply WP.spec_bind (lane_after_spec self)
  rintro empty ⟨empty_abcd, empty_efgh⟩
  unfold arm_hashes.Head.hash_values_loop
  apply WP.spec_bind (every_place_giving (fun place before lane => before = empty → Loaded self (tails place) lane)
    _ (fun lanes => (self, lanes)) _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside
    have ending_is := List.getElem?_eq_getElem (l := ends.val) (i := index.val) (by simpa using inside)
    have value_is := List.getElem?_eq_getElem (l := values.val) (i := index.val) (by simpa using inside)
    unfold arm_hashes.Head.hash_values_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ value_is, array_read _ _ _ ending_is, bind_ok]
    apply WP.spec_bind (halves_of_spec _); intro halves halves_are
    apply WP.spec_bind (joined_spec _ halves); intro words4 words4_are
    apply WP.spec_bind padding_start_spec; intro padding padding_is
    apply WP.spec_bind (joined_spec halves padding); intro words8 words8_are
    simp only [array_read_mut _ _ _ current_is, bind_ok, uncurry_apply_pair, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, ?_⟩
    rintro rfl
    refine ⟨empty_abcd, empty_efgh, rfl, ?_⟩
    have register_length (register : Arm.Register) : (registerBytes register).length = 16 := by
      simp [registerBytes, wordBytes, Arm.words, bigEndian_length]
    have half_length (register : Arm.Register) : (halfBytes register).length = 16 := by
      simp [halfBytes, bigEndian_length]
    have last : registerBytes words12 = List.replicate 12 0 ++ bigEndian 4 (8 * (64 + 38)) := by
      rw [registerBytes, words12_are]
      decide +kernel
    rw [tails_are index.val _ _ ending_is value_is, value_block _ _ _ first_length (by simp [half_length])
      (register_length _), Array.make_val]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, good.words_are, words4_are, words8_are, last,
      halves_are, padding_is]
    rfl
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.Head.hash_values_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro _ ⟨lanes, rfl, lanes_are⟩
  simp only [uncurry_apply_pair]
  apply loaded_lanes_spec self start first good lanes tails
  intro place lane lane_is
  have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
  obtain ⟨other, other_is, loaded⟩ := lanes_are place empty (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
  rw [lane_is] at other_is
  cases other_is
  exact loaded rfl

end ShrincsProofs.Rust.ArmNodes
