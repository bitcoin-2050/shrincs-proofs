/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

An address and the values after it, hashed together (`Start::compress_values` of `src/arm_hashes.rs`), as Aeneas
translated it: the message is written one register at a time, block after block, and its padding with it.
-/
import ShrincsProofs.Rust.ArmGroups
import ShrincsProofs.Rust.WholeKeys

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues
open ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.ArmMessages
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.WholeKeys ShrincsProofs.Rust.ArmNodes
open ShrincsProofs.Rust.ArmGroups ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmCompress

open bitcoin2050_shrincs

/-! ## A loop of known length -/

theorem loop_turn {state result : Type} (body : state → Result (ControlFlow state result)) (now next : state)
    (turn : body now = ok (ControlFlow.cont next)) : loop body now = loop body next := by
  rw [loop.eq_def, turn]
  simp only [bind_ok]

theorem loop_stop {state result : Type} (body : state → Result (ControlFlow state result)) (now : state) (last : result)
    (stop : body now = ok (ControlFlow.done last)) : loop body now = ok last := by
  rw [loop.eq_def, stop]
  simp only [bind_ok]

theorem one_element {item : Type} (values : Array item 1#usize) : ∃ value, values = Array.make 1#usize [value] := by
  obtain ⟨value, items_are⟩ := List.length_eq_one_iff.mp (show values.val.length = 1 by simp)
  exact ⟨value, Aeneas.Std.Array.ext _ _ (by rw [items_are, Array.make_val])⟩

theorem one_read {item : Type} (value : item) : Array.index_usize (Array.make 1#usize [value]) 0#usize = ok value :=
  array_read _ _ _ rfl

theorem one_set {item : Type} (value after : item) :
    Aeneas.Std.Array.set (Array.make 1#usize [value]) 0#usize after = Array.make 1#usize [after] :=
  Aeneas.Std.Array.ext _ _ (by rw [Array.make_val]; rfl)

theorem one_read_mut {item : Type} (value : item) : Array.index_mut_usize (Array.make 1#usize [value]) 0#usize
    = ok (value, Aeneas.Std.Array.set (Array.make 1#usize [value]) 0#usize) :=
  array_read_mut _ _ _ rfl

theorem one_step : ∃ next : Std.Usize, 0#usize + 1#usize = ok next ∧ next = 1#usize := by
  obtain ⟨next, next_is, next_value⟩ := next_index 0#usize 1#usize (by decide)
  exact ⟨next, next_is, by scalar_tac⟩

/-! ## The bytes of the message -/

/-- What follows the address, sixteen bytes at a time: the values, the start of the padding, zeros. -/
def pieceAt (values : List Arm.Register) (place : Nat) : List Nat :=
  match values[place]? with
  | some value => registerBytes value
  | none => if place = values.length then 0x80 :: List.replicate 15 0 else List.replicate 16 0

def piecesBefore (values : List Arm.Register) (count : Nat) : List Nat := (List.range count).flatMap (pieceAt values)

theorem piecesBefore_next (values : List Arm.Register) (count : Nat) :
    piecesBefore values (count + 1) = piecesBefore values count ++ pieceAt values count := by
  simp [piecesBefore, List.range_succ]

theorem piecesBefore_values (values : List Arm.Register) :
    piecesBefore values values.length = values.flatMap registerBytes := by
  have all : ∀ count, count ≤ values.length → piecesBefore values count = (values.take count).flatMap registerBytes := by
    intro count
    induction count with
    | zero => intro _; simp [piecesBefore]
    | succ count induction_hypothesis =>
      intro inside
      have there := List.getElem?_eq_getElem (l := values) (i := count) (by omega)
      rw [piecesBefore_next, induction_hypothesis (by omega), List.take_add_one, there, pieceAt, there]
      simp only [Option.toList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simpa using all values.length (le_refl _)

/-- After the values come one bit and zeros only. -/
theorem piecesBefore_padded (values : List Arm.Register) (more : Nat) :
    piecesBefore values (values.length + 1 + more)
      = values.flatMap registerBytes ++ 0x80 :: List.replicate (15 + 16 * more) 0 := by
  induction more with
  | zero => simp [piecesBefore_next, piecesBefore_values, pieceAt]
  | succ more induction_hypothesis =>
    have past : values[values.length + 1 + more]? = none := List.getElem?_eq_none (by omega)
    rw [← Nat.add_assoc, piecesBefore_next, induction_hypothesis, pieceAt, past]
    simp only [show values.length + 1 + more ≠ values.length by omega, ite_false, List.append_assoc, List.cons_append,
      List.replicate_append_replicate]
    rw [show 15 + 16 * more + 16 = 15 + 16 * (more + 1) by ring]

theorem flatMap_registerBytes_length (registers : List Arm.Register) :
    (registers.flatMap registerBytes).length = 16 * registers.length := by
  induction registers with
  | nil => rfl
  | cons register registers induction_hypothesis =>
    rw [List.flatMap_cons, List.length_append, induction_hypothesis, registerBytes_length, List.length_cons]
    ring

/-- The bytes `loaded` were given to the blocks, and `message` is where the message stands after them. -/
structure Loaded (hashAddress : address.Address) (values : List Arm.Register) (loaded : List Nat)
    (message : arm_hashes.MessageOfValues) : Prop where
  length_is : loaded.length = 16 * message.given.val
  bytes_are : loaded ++ (halfBytes message.last_piece).drop 10
    = if message.given.val = 0 then (addressValues hashAddress).drop 16
      else addressValues hashAddress ++ piecesBefore values (message.given.val - 1)

theorem zero_halves_spec : ∃ zero halves, arm_vectors.zero = ok zero ∧ arm_vectors.halves_of zero = ok halves ∧
    halfBytes halves = List.replicate 16 0 := by
  obtain ⟨halves, halves_are, bytes_are⟩ := value_of_spec (halves_of_spec 0)
  refine ⟨0, halves, ?_, halves_are, ?_⟩
  · simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32]
    rfl
  · rw [bytes_are]; decide

/-- **The next sixteen bytes after the address.** -/
theorem piece_spec (values : Slice Arm.Register) (place : Std.Usize) :
    ∃ piece, (match core.cmp.impls.OrdUsize.cmp place (Slice.len values) with
      | Ordering.lt => do
        let value ← Slice.index_usize values place
        arm_vectors.halves_of value
      | Ordering.eq => arm_vectors.padding_start
      | Ordering.gt => do
        let value ← arm_vectors.zero
        arm_vectors.halves_of value) = ok piece ∧ halfBytes piece = pieceAt values.val place.val := by
  have compared : core.cmp.impls.OrdUsize.cmp place (Slice.len values) = compare place.val values.val.length := rfl
  rw [compared, pieceAt]
  rcases lt_trichotomy place.val values.val.length with before | same | past
  · have there := List.getElem?_eq_getElem before
    obtain ⟨piece, piece_is, piece_value⟩ := value_of_spec (halves_of_spec values.val[place.val])
    rw [Nat.compare_eq_lt.mpr before, there]
    exact ⟨piece, by simp only [slice_read _ _ _ there, bind_ok, piece_is], piece_value⟩
  · obtain ⟨piece, piece_is, piece_value⟩ := value_of_spec padding_start_spec
    rw [Nat.compare_eq_eq.mpr same, List.getElem?_eq_none (by omega)]
    exact ⟨piece, piece_is, by simp only [same, ↓reduceIte, piece_value]⟩
  · obtain ⟨zero, piece, zero_is, piece_is, piece_value⟩ := zero_halves_spec
    rw [Nat.compare_eq_gt.mpr past, List.getElem?_eq_none (by omega)]
    exact ⟨piece, by simp only [zero_is, bind_ok, piece_is],
      by simp only [show place.val ≠ values.val.length by omega, ↓reduceIte, piece_value]⟩

/-- **The next register of a message.** -/
theorem next_words_spec (hashAddress : address.Address) (values : Slice Arm.Register) (loaded : List Nat)
    (message : arm_hashes.MessageOfValues) (few : message.given.val < 2 ^ 20) (good : Loaded hashAddress values.val loaded message) :
    ∃ words next, arm_hashes.MessageOfValues.next_words message hashAddress values = ok (words, next) ∧
      next.given.val = message.given.val + 1 ∧ Loaded hashAddress values.val (loaded ++ registerBytes words) next := by
  obtain ⟨length_is, bytes_are⟩ := good
  obtain ⟨given, given_is, given_value⟩ := value_of_spec
    (UScalar.add_spec (x := message.given) (y := 1#usize) (by scalar_tac))
  have given_next : given.val = message.given.val + 1 := by simpa using given_value
  have cut (bytes : List Nat) : bytes.take 10 ++ bytes.drop 10 = bytes := List.take_append_drop 10 bytes
  unfold arm_hashes.MessageOfValues.next_words
  simp only [given_is, bind_ok]
  by_cases first : message.given.val = 0
  · obtain ⟨words, words_are, words_value⟩ := value_of_spec (first_words_spec hashAddress)
    have is_first : given = 1#usize := by scalar_tac
    simp only [is_first, ↓reduceIte, words_are, bind_ok]
    refine ⟨_, _, rfl, by simp [first], ?_, ?_⟩
    · rw [List.length_append, length_is, registerBytes_length, first]; simp
    · have nothing : loaded = [] := List.eq_nil_of_length_eq_zero (by rw [length_is, first])
      rw [ite_eq_left first, nothing] at bytes_are
      simp only [nothing, List.nil_append] at bytes_are ⊢
      rw [words_value, bytes_are, ite_eq_right (by simp)]
      simp [piecesBefore]
  · have not_first : given ≠ 1#usize := by scalar_tac
    obtain ⟨place, place_is, place_value⟩ := value_of_spec
      (UScalar.sub_spec (x := given) (y := 2#usize) (by scalar_tac))
    have place_of : place.val = message.given.val - 1 := by scalar_tac
    rw [ite_eq_right first] at bytes_are
    simp only [not_first, ↓reduceIte, place_is, lift, bind_ok]
    obtain ⟨piece, piece_is, piece_value⟩ := piece_spec values place
    obtain ⟨words, words_are, words_value⟩ := value_of_spec (joined_spec message.last_piece piece)
    refine ⟨words, { last_piece := piece, given }, ?_, given_next, ?_, ?_⟩
    · refine (congrArg (fun result => result >>= _) piece_is).trans ?_
      exact (bind_ok _ _).trans (by simp only [words_are, bind_ok])
    · rw [List.length_append, length_is, registerBytes_length, given_next]; ring
    · simp only
      rw [ite_eq_right (by omega), given_next, words_value, List.append_assoc, List.append_assoc, cut, ← List.append_assoc,
        bytes_are, piece_value, place_of, List.append_assoc, ← piecesBefore_next]
      congr 2
      omega

/-- **The next block of a message**, four registers. -/
theorem next_block_spec (hashAddress : address.Address) (values : Slice Arm.Register) (loaded : List Nat)
    (message : arm_hashes.MessageOfValues) (few : message.given.val + 4 < 2 ^ 20)
    (good : Loaded hashAddress values.val loaded message) :
    ∃ words next, arm_hashes.MessageOfValues.next_block message hashAddress values = ok (words, next) ∧
      next.given.val = message.given.val + 4 ∧
      Loaded hashAddress values.val (loaded ++ words.val.flatMap registerBytes) next := by
  obtain ⟨words0, message1, is0, given1, good1⟩ := next_words_spec hashAddress values loaded message (by omega) good
  obtain ⟨words1, message2, is1, given2, good2⟩ := next_words_spec hashAddress values _ message1 (by omega) good1
  obtain ⟨words2, message3, is2, given3, good3⟩ := next_words_spec hashAddress values _ message2 (by omega) good2
  obtain ⟨words3, message4, is3, given4, good4⟩ := next_words_spec hashAddress values _ message3 (by omega) good3
  refine ⟨Array.make 4#usize [words0, words1, words2, words3], message4, ?_, by omega, ?_⟩
  · unfold arm_hashes.MessageOfValues.next_block arm_hashes.MessageOfValues.next_block_loop
    simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
    have turn (now next : arm_hashes.MessageOfValues) (place placeAfter : Std.Usize) (registers : Array Arm.Register 4#usize)
        (words : Arm.Register) (low : place.val < 4) (after_is : placeAfter.val = place.val + 1)
        (is : arm_hashes.MessageOfValues.next_words now hashAddress values = ok (words, next)) :
        arm_hashes.MessageOfValues.next_block_loop.body hashAddress values now registers place
          = ok (ControlFlow.cont (next, registers.set place words, placeAfter)) := by
      have width : arm_vectors.WORDS_PER_VECTOR.val = 4 := by simp [arm_vectors.WORDS_PER_VECTOR]
      have below : place < arm_vectors.WORDS_PER_VECTOR := by scalar_tac
      have there := List.getElem?_eq_getElem (l := registers.val) (i := place.val) (by simpa using low)
      obtain ⟨following, following_is, following_value⟩ := next_index place arm_vectors.WORDS_PER_VECTOR (by omega)
      have same : following = placeAfter := by scalar_tac
      unfold arm_hashes.MessageOfValues.next_block_loop.body
      simp only [below, ↓reduceIte, is, bind_ok, uncurry_apply_pair, array_write _ _ _ _ there, following_is, same]
    rw [loop_turn _ _ _ (turn message message1 0#usize 1#usize _ words0 (by decide) (by decide) is0),
      loop_turn _ _ _ (turn message1 message2 1#usize 2#usize _ words1 (by decide) (by decide) is1),
      loop_turn _ _ _ (turn message2 message3 2#usize 3#usize _ words2 (by decide) (by decide) is2),
      loop_turn _ _ _ (turn message3 message4 3#usize 4#usize _ words3 (by decide) (by decide) is3)]
    refine loop_stop _ _ _ ?_
    have width : arm_vectors.WORDS_PER_VECTOR.val = 4 := by simp [arm_vectors.WORDS_PER_VECTOR]
    have past : ¬ 4#usize < arm_vectors.WORDS_PER_VECTOR := by scalar_tac
    simp only [arm_hashes.MessageOfValues.next_block_loop.body, past, ↓reduceIte]
    rfl
  · simpa [List.append_assoc] using good4

/-! ## The blocks -/

/-- The blocks that the address and `count` values take, with the padding. -/
theorem blocks_of_values_spec (count : Std.Usize) (few : count.val < 2 ^ 16) :
    arm_hashes.blocks_of_values count ⦃ blocks => blocks.val = (22 + 16 * count.val + 9 + 63) / 64 ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  have least : arm_hashes.MIN_PADDING_BYTES.val = 9 := by simp [arm_hashes.MIN_PADDING_BYTES]
  have block : params.SHA256_BLOCK_SIZE_BYTES = 64#usize := by simp [params.SHA256_BLOCK_SIZE_BYTES]
  unfold arm_hashes.blocks_of_values
  step as ⟨ values, values_are ⟩
  step as ⟨ tail, tail_is ⟩
  step as ⟨ padded, padded_is ⟩
  rw [block]
  unfold core.num.Usize.div_ceil UScalar.div_ceil
  split
  · rename_i zero
    simp at zero
  · simp only [WP.spec_ok, UScalar.ofNatCore_val_eq]
    rw [Nat.ceilDiv_eq_add_pred_div, padded_is, least, tail_is, address_bytes, values_are, hash_bytes]
    rfl

/-- **The registers loaded until the last block are the message and its padding**, but for the length. -/
theorem loaded_is_padded (hashAddress : address.Address) (values : List Arm.Register) (loaded : List Nat)
    (message : arm_hashes.MessageOfValues) (good : Loaded hashAddress values loaded message)
    (all : message.given.val = 4 * ((22 + 16 * values.length + 9 + 63) / 64)) (few : values.length < 2 ^ 16) :
    ∃ front, loaded = front ++ List.replicate 4 0 ∧
      front ++ bigEndian 4 (8 * (64 + (22 + 16 * values.length)))
        = (addressValues hashAddress ++ values.flatMap registerBytes)
          ++ paddingAfter (addressValues hashAddress ++ values.flatMap registerBytes).length := by
  obtain ⟨length_is, bytes_are⟩ := good
  have total : (addressValues hashAddress ++ values.flatMap registerBytes).length = 22 + 16 * values.length := by
    rw [List.length_append, addressValues_length, flatMap_registerBytes_length]
  obtain ⟨more, more_is⟩ : ∃ more, message.given.val - 1 = values.length + 1 + more :=
    ⟨message.given.val - 2 - values.length, by omega⟩
  rw [ite_eq_right (by omega), more_is, piecesBefore_padded, ← List.append_assoc] at bytes_are
  have zeros_are : addressValues hashAddress ++ values.flatMap registerBytes ++ 0x80 :: List.replicate (15 + 16 * more) 0
      = (addressValues hashAddress ++ values.flatMap registerBytes
          ++ 0x80 :: List.replicate (16 * message.given.val - 27 - 16 * values.length) 0 ++ List.replicate 4 0)
        ++ List.replicate 6 0 := by
    rw [show 15 + 16 * more = (16 * message.given.val - 27 - 16 * values.length) + (4 + 6) by omega,
      ← List.replicate_append_replicate, ← List.replicate_append_replicate]
    simp only [List.append_assoc, List.cons_append]
  rw [zeros_are] at bytes_are
  have same := (List.append_inj bytes_are (by
    simp only [List.length_append, List.length_cons, List.length_replicate, length_is] at total ⊢
    omega)).1
  refine ⟨_, same, ?_⟩
  have gap : (119 - (22 + 16 * values.length) % 64) % 64 + 4 = 16 * message.given.val - 27 - 16 * values.length := by omega
  rw [paddingAfter, total, bigEndian_eight _ (by omega), ← gap, ← List.replicate_append_replicate]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## The rounds of one block -/

/-- **One block, its schedule and its feed forward**, the registers being loaded, whatever comes after. -/
theorem compress_block_spec {answer : Type} (before : arm_hashes.Lane) (registers : Array Arm.Register 4#usize)
    (start : HashWords) (start_is : Arm.hashOf before.abcd before.efgh = start)
    (rest : Array arm_hashes.Lane 1#usize → Result answer) (promise : answer → Prop)
    (after_kept : ∀ lane : arm_hashes.Lane, Arm.hashOf lane.abcd lane.efgh = compress start (registers.val.flatMap Arm.words) →
      rest (Array.make 1#usize [lane]) ⦃ promise ⦄) :
    (do
      let lanes3 ← arm_hashes.sixteen_extending_rounds (Array.make 1#usize [{ before with words := registers }]) 0#usize
      let lanes4 ← arm_hashes.sixteen_extending_rounds lanes3 4#usize
      let lanes5 ← arm_hashes.sixteen_extending_rounds lanes4 8#usize
      let lanes6 ← arm_hashes.last_rounds 0#usize lanes5 12#usize
      let lanes7 ← arm_hashes.last_rounds 1#usize lanes6 13#usize
      let lanes8 ← arm_hashes.last_rounds 2#usize lanes7 14#usize
      let lanes9 ← arm_hashes.last_rounds 3#usize lanes8 15#usize
      let lanes10 ← arm_hashes.add_states lanes9 (Array.make 1#usize [before])
      rest lanes10) ⦃ promise ⦄ := by
  let blocks : Nat → List Word := fun _ => registers.val.flatMap Arm.words
  have lengths : ∀ place, place < (1#usize : Std.Usize).val → (blocks place).length = 16 := fun _ _ => block_length _
  have running : AllRunning (fun _ => start) blocks 0 0 (Array.make 1#usize [{ before with words := registers }]) := by
    intro place lane lane_is
    have first : place = 0 := by
      have inside := (List.getElem?_eq_some_iff.mp lane_is).1
      simpa using inside
    subst first
    obtain rfl : { before with words := registers } = lane := by simpa using lane_is
    exact running_from_zero start _ _ start_is registers
  apply WP.spec_bind (sixteen_extending_rounds_spec _ 0#usize _ blocks (by simp) (by simp) lengths running)
  intro lanes3 running3
  apply WP.spec_bind (sixteen_extending_rounds_spec lanes3 4#usize _ blocks (by simp) (by simp) lengths running3)
  intro lanes4 running4
  apply WP.spec_bind (sixteen_extending_rounds_spec lanes4 8#usize _ blocks (by simp) (by simp) lengths running4)
  intro lanes5 running5
  apply WP.spec_bind (last_rounds_spec 0#usize lanes5 12#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running5)
  intro lanes6 running6
  apply WP.spec_bind (last_rounds_spec 1#usize lanes6 13#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running6)
  intro lanes7 running7
  apply WP.spec_bind (last_rounds_spec 2#usize lanes7 14#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running7)
  intro lanes8 running8
  apply WP.spec_bind (last_rounds_spec 3#usize lanes8 15#usize _ blocks 12 (by simp) (by simp) (by simp) (by simp) running8)
  intro lanes9 running9
  obtain ⟨lane, lane_is⟩ : ∃ lane, lanes9 = Array.make 1#usize [lane] := one_element lanes9
  subst lane_is
  have hash_is := (running9 0 lane rfl).1
  rw [show 4 * ((15#usize : Std.Usize).val + 1) = 64 by simp, after_all _ _ (lengths 0 (by simp))] at hash_is
  have below : (0#usize : Std.Usize) < 1#usize := by decide
  have past : ¬ (1#usize : Std.Usize) < 1#usize := by decide
  let summed : arm_hashes.Lane :=
    { lane with abcd := Arm.addWords lane.abcd before.abcd, efgh := Arm.addWords lane.efgh before.efgh }
  have turn : arm_hashes.add_states_loop.body (Array.make 1#usize [before]) (Array.make 1#usize [lane]) 0#usize
      = ok (ControlFlow.cont (Array.make 1#usize [summed], 1#usize)) := by
    obtain ⟨next, next_is, next_one⟩ := one_step
    unfold arm_hashes.add_states_loop.body arm_vectors.sum
    simp only [below, ↓reduceIte, one_read, bind_ok,
      core.core_arch.arm_shared.neon.generated.vaddq_u32, one_read_mut, one_set, uncurry_apply_pair,
      next_is, next_one]
    rfl
  have stop : arm_hashes.add_states_loop.body (Array.make 1#usize [before]) (Array.make 1#usize [summed]) 1#usize
      = ok (ControlFlow.done (Array.make 1#usize [summed])) := by
    simp only [arm_hashes.add_states_loop.body, past, ↓reduceIte]
  unfold arm_hashes.add_states arm_hashes.add_states_loop
  rw [loop_turn _ _ _ turn, loop_stop _ _ _ stop, bind_ok]
  refine after_kept summed ?_
  rw [compress, ← hash_is, ← start_is]
  simp only [summed, Arm.hashOf, Arm.word_addWords, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide]

/-! ## The message, block after block -/

theorem load_next_block_is (lane : arm_hashes.Lane) (message next : arm_hashes.MessageOfValues)
    (hashAddress : address.Address) (values : Slice Arm.Register) (words : Array Arm.Register 4#usize)
    (block_is : arm_hashes.MessageOfValues.next_block message hashAddress values = ok (words, next)) :
    arm_hashes.load_next_blocks (Array.make 1#usize [lane]) (Array.make 1#usize [message])
        (Array.make 1#usize [hashAddress]) (Array.make 1#usize [values])
      = ok (Array.make 1#usize [{ lane with words }], Array.make 1#usize [next]) := by
  obtain ⟨one, one_is, one_value⟩ := one_step
  have below : (0#usize : Std.Usize) < 1#usize := by decide
  have past : ¬ (1#usize : Std.Usize) < 1#usize := by decide
  unfold arm_hashes.load_next_blocks arm_hashes.load_next_blocks_loop
  rw [loop_turn _ _ (Array.make 1#usize [{ lane with words }], Array.make 1#usize [next], 1#usize) (by
      simp only [arm_hashes.load_next_blocks_loop.body, arm_hashes.next_block_of, below, ↓reduceIte, one_read_mut,
        one_read, bind_ok, uncurry_apply_pair, block_is, one_is, one_value, one_set]),
    loop_stop _ _ _ (by simp only [arm_hashes.load_next_blocks_loop.body, past, ↓reduceIte]; rfl)]

theorem end_message_is (lane : arm_hashes.Lane) (length last : Arm.Register) (left : Std.Usize) (none_left : left.val = 0)
    (last_is : lane.words.val[3]? = some last) :
    arm_hashes.end_messages (Array.make 1#usize [lane]) length left
      = ok (Array.make 1#usize [{ lane with words := lane.words.set 3#usize (Arm.addWords last length) }]) := by
  obtain ⟨one, one_is, one_value⟩ := one_step
  have below : (0#usize : Std.Usize) < 1#usize := by decide
  have past : ¬ (1#usize : Std.Usize) < 1#usize := by decide
  have nothing : ¬ left > 0#usize := by scalar_tac
  unfold arm_hashes.end_messages arm_hashes.end_messages_loop
  rw [ite_eq_right nothing, loop_turn _ _
      (Array.make 1#usize [{ lane with words := lane.words.set 3#usize (Arm.addWords last length) }], 1#usize) (by
      simp only [arm_hashes.end_messages_loop.body, arm_vectors.sum, below, ↓reduceIte, one_read_mut,
        one_read, bind_ok, uncurry_apply_pair, one_is, one_value, one_set, array_read _ 3#usize _ last_is,
        core.core_arch.arm_shared.neon.generated.vaddq_u32, array_write _ 3#usize _ _ last_is]),
    loop_stop _ _ _ (by simp only [arm_hashes.end_messages_loop.body, past, ↓reduceIte]; rfl)]

/-- The length goes in the last register of the last block. -/
theorem with_length_is (loaded front : List Nat) (words : Array Arm.Register 4#usize) (last length : Arm.Register)
    (bits : Nat) (small : bits < 2 ^ 32) (last_is : words.val[3]? = some last)
    (loaded_is : loaded ++ words.val.flatMap registerBytes = front ++ List.replicate 4 0)
    (length_is : Arm.words length = [0, 0, 0, BitVec.ofNat 32 bits]) :
    loaded ++ (words.set 3#usize (Arm.addWords last length)).val.flatMap registerBytes = front ++ bigEndian 4 bits := by
  obtain ⟨word0, word1, word2, word3, rfl⟩ := four_elements words
  obtain rfl : word3 = last := by simpa using last_is
  have sizes := congrArg List.length loaded_is
  simp only [Array.make_val, List.flatMap_cons, List.flatMap_nil, List.length_append, registerBytes_length,
    List.length_replicate, List.length_nil] at sizes
  have halves : loaded ++ registerBytes word0 ++ registerBytes word1 ++ registerBytes word2 ++ registerBytes word3
      = front.take (front.length - 12) ++ (front.drop (front.length - 12) ++ List.replicate 4 0) := by
    rw [← List.append_assoc (front.take _), List.take_append_drop, ← loaded_is]
    simp [List.append_assoc]
  obtain ⟨before, after⟩ := List.append_inj halves (by
    simp only [List.length_append, registerBytes_length, List.length_take]; omega)
  have with_length := registerBytes_with_length word3 length _ bits small
    (by rw [List.length_drop]; omega) after length_is
  have set_is : ((Array.make 4#usize [word0, word1, word2, word3]).set 3#usize (Arm.addWords word3 length)).val
      = [word0, word1, word2, Arm.addWords word3 length] := rfl
  rw [set_is]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, with_length]
  simp only [← List.append_assoc, before, List.take_append_drop]

/-- The bytes of a block, hashed after those before it. -/
theorem hash_one_more (start : HashWords) (loaded : List Nat) (blocks : Nat) (loaded_length : loaded.length = 64 * blocks)
    (registers : Array Arm.Register 4#usize) :
    compress (hashBlocks start loaded) (registers.val.flatMap Arm.words)
      = hashBlocks start (loaded ++ registers.val.flatMap registerBytes) := by
  rw [hashBlocks_append _ _ _ (by omega), hashBlocks_block _ (registers.val.flatMap registerBytes)
    (by rw [flatMap_registerBytes_length]; simp), words_of_registers registers.val (by simp)]

/-- Where the hash stands before a block: the message loaded until there, its bytes hashed, or all of it with its
padding. -/
structure HashedUntil (start : HashWords) (hashAddress : address.Address) (values : List Arm.Register) (blocks : Nat)
    (lanes : Array arm_hashes.Lane 1#usize) (messages : Array arm_hashes.MessageOfValues 1#usize) (block : Nat) : Prop where
  inside : block ≤ blocks
  state_is : ∃ lane message loaded, lanes = Array.make 1#usize [lane] ∧ messages = Array.make 1#usize [message] ∧
    message.given.val = 4 * block ∧ Loaded hashAddress values loaded message ∧
    Arm.hashOf lane.abcd lane.efgh = if block < blocks then hashBlocks start loaded
      else hashBlocks start ((addressValues hashAddress ++ values.flatMap registerBytes)
        ++ paddingAfter (addressValues hashAddress ++ values.flatMap registerBytes).length)

theorem compress_values_loop_spec (start : HashWords) (hashAddress : address.Address) (values : Slice Arm.Register)
    (few : values.val.length < 2 ^ 10) (length : Arm.Register)
    (length_is : Arm.words length = [0, 0, 0, BitVec.ofNat 32 (8 * (64 + (22 + 16 * values.val.length)))])
    (count : Std.Usize) (count_is : count.val = (22 + 16 * values.val.length + 9 + 63) / 64)
    (lanes : Array arm_hashes.Lane 1#usize) (messages : Array arm_hashes.MessageOfValues 1#usize)
    (ready : HashedUntil start hashAddress values.val count.val lanes messages 0) :
    arm_hashes.Start.compress_values_loop (Array.make 1#usize [hashAddress]) (Array.make 1#usize [values]) length count
      lanes messages 0#usize ⦃ result => ∃ lane, result = Array.make 1#usize [lane] ∧
        Arm.hashOf lane.abcd lane.efgh = hashBlocks start ((addressValues hashAddress ++ values.val.flatMap registerBytes)
          ++ paddingAfter (addressValues hashAddress ++ values.val.flatMap registerBytes).length) ⦄ := by
  unfold arm_hashes.Start.compress_values_loop
  apply loop.spec_decr_nat (fun current => count.val - current.2.2.val)
    (fun current => HashedUntil start hashAddress values.val count.val current.1 current.2.1 current.2.2.val)
  · rintro ⟨lanes, messages, block⟩ ⟨inside, lane, message, loaded, rfl, rfl, given, good, hash_is⟩
    dsimp only at inside given hash_is ⊢
    unfold arm_hashes.Start.compress_values_loop.body
    by_cases below : block.val < count.val
    · have below_count : block < count := by scalar_tac
      obtain ⟨words, next, words_are, next_given, next_good⟩ := next_block_spec hashAddress values loaded message
        (by omega) good
      obtain ⟨left, left_is, left_value⟩ := value_of_spec (UScalar.sub_spec (x := count) (y := block) (by scalar_tac))
      obtain ⟨more, more_is, more_value⟩ := value_of_spec (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
      have more_left : more.val = count.val - block.val - 1 := by scalar_tac
      obtain ⟨blockAfter, after_is, after_value⟩ := next_index block count below
      have loaded_length : loaded.length = 64 * block.val := by rw [good.length_is, given]; ring
      rw [ite_eq_left below] at hash_is
      simp only [below_count, ↓reduceIte, load_next_block_is _ _ _ _ _ _ words_are, left_is, more_is, bind_ok,
        uncurry_apply_pair]
      by_cases last : block.val + 1 < count.val
      · have some_left : more > 0#usize := by scalar_tac
        have no_end : arm_hashes.end_messages (Array.make 1#usize [{ lane with words }]) length more
            = ok (Array.make 1#usize [{ lane with words }]) := by
          simp only [arm_hashes.end_messages, some_left, ↓reduceIte]
        rw [no_end, bind_ok]
        refine compress_block_spec lane words _ hash_is _ _ fun after after_hash => ?_
        rw [hash_one_more _ _ _ loaded_length] at after_hash
        simp only [after_is, bind_ok, WP.spec_ok, after_value]
        refine ⟨⟨by omega, after, next, _, rfl, rfl, by omega, next_good, ?_⟩, by omega⟩
        rw [ite_eq_left last, after_hash]
      · have register_last := List.getElem?_eq_getElem (l := words.val) (i := 3) (by simp)
        rw [end_message_is { lane with words } length _ more (by omega) register_last, bind_ok]
        refine compress_block_spec lane _ _ hash_is _ _ fun after after_hash => ?_
        rw [hash_one_more _ _ _ loaded_length] at after_hash
        simp only [after_is, bind_ok, WP.spec_ok, after_value]
        refine ⟨⟨by omega, after, next, _, rfl, rfl, by omega, next_good, ?_⟩, by omega⟩
        obtain ⟨front, front_is, padded⟩ := loaded_is_padded hashAddress values.val _ next next_good (by omega) (by omega)
        rw [ite_eq_right last, after_hash, ← padded, with_length_is loaded front words _ length _ (by omega) register_last
          front_is length_is]
    · have past : ¬ block < count := by scalar_tac
      simp only [past, ↓reduceIte, WP.spec_ok]
      rw [ite_eq_right below] at hash_is
      exact ⟨lane, rfl, hash_is⟩
  · exact ready

/-- **An address and values, hashed together**: the hash of the whole message, from the state that the hashes start from. -/
theorem compress_values_spec (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (hashAddress : address.Address) (values : Slice Arm.Register)
    (few : values.length < 2 ^ 10) :
    arm_hashes.Start.compress_values self (Array.make 1#usize [hashAddress]) (Array.make 1#usize [values]) ⦃ outputs =>
      ∃ output, outputs = Array.make 1#usize [output] ∧
        registerBytes output = messageHash start (addressValues hashAddress ++ values.val.flatMap registerBytes) ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  have below : (0#usize : Std.Usize) < 1#usize := by decide
  have past : ¬ (1#usize : Std.Usize) < 1#usize := by decide
  obtain ⟨one, one_is, one_value⟩ := one_step
  unfold arm_hashes.Start.compress_values arm_hashes.values_in_each
  simp only [one_read, bind_ok]
  have count_is : (Slice.len values).val = values.val.length := Slice.len_val values
  step as ⟨ bytes, bytes_are ⟩
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 22 + 16 * values.val.length := by rw [tail_is, address_bytes, bytes_are, hash_bytes, count_is]
  apply WP.spec_bind (length_words_spec tail (by rw [tail_value]; scalar_tac))
  intro length length_is
  rw [tail_value] at length_is
  apply WP.spec_bind (blocks_of_values_spec (Slice.len values) (by rw [count_is]; scalar_tac))
  intro blocks blocks_are
  rw [count_is] at blocks_are
  obtain ⟨zero, zero_is⟩ : ∃ zero, arm_vectors.zero = ok zero := ⟨_, rfl⟩
  obtain ⟨halves, halves_are, halves_value⟩ := value_of_spec (end_of_address_spec hashAddress)
  obtain ⟨padding, padding_is, _⟩ := value_of_spec padding_start_spec
  have messages_are : arm_hashes.starts_of_messages (Array.make 1#usize [hashAddress])
      = ok (Array.make 1#usize [{ last_piece := halves, given := 0#usize }]) := by
    have single : Array.repeat 1#usize ({ last_piece := padding, given := 0#usize } : arm_hashes.MessageOfValues)
        = Array.make 1#usize [{ last_piece := padding, given := 0#usize }] := rfl
    unfold arm_hashes.starts_of_messages arm_hashes.starts_of_messages_loop
    simp only [padding_is, bind_ok, single]
    rw [loop_turn _ _ (Array.make 1#usize [{ last_piece := halves, given := 0#usize }], 1#usize) (by
        simp only [arm_hashes.starts_of_messages_loop.body, arm_hashes.end_of_address_of, below, ↓reduceIte, one_read,
          one_read_mut, bind_ok, halves_are, one_is, one_value, one_set, uncurry_apply_pair]),
      loop_stop _ _ _ (by simp only [arm_hashes.starts_of_messages_loop.body, past, ↓reduceIte]; rfl)]
  simp only [zero_is, messages_are, bind_ok]
  refine WP.spec_bind (compress_values_loop_spec start hashAddress values few length length_is blocks blocks_are _ _
    ⟨Nat.zero_le _, { abcd := self.abcd, efgh := self.efgh, words := Array.repeat 4#usize zero }, _, [], rfl, rfl, rfl,
      ⟨rfl, by simpa using halves_value⟩, ?_⟩) ?_
  · rw [ite_eq_left (by omega), hashBlocks_short _ _ (by decide)]
    exact start_is
  rintro lanes ⟨lane, rfl, hash_is⟩
  have outputs_are : arm_hashes.first_halves (Array.make 1#usize [lane]) = ok (Array.make 1#usize [lane.abcd]) := by
    have single : Array.repeat 1#usize zero = Array.make 1#usize [zero] := rfl
    unfold arm_hashes.first_halves arm_hashes.first_halves_loop
    simp only [zero_is, bind_ok, single]
    rw [loop_turn _ _ (Array.make 1#usize [lane.abcd], 1#usize) (by
        simp only [arm_hashes.first_halves_loop.body, below, ↓reduceIte, one_read, bind_ok, one_is, one_value, one_set,
          array_write (Array.make 1#usize [zero]) 0#usize zero _ rfl]),
      loop_stop _ _ _ (by simp only [arm_hashes.first_halves_loop.body, past, ↓reduceIte]; rfl)]
  rw [outputs_are, WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [messageHash, ← hash_is, registerBytes, digestBytes]
  simp [wordBytes, Arm.words, Arm.hashOf, bigEndian_length, List.take_append, List.take_of_length_le]

end ShrincsProofs.Rust.ArmCompress
