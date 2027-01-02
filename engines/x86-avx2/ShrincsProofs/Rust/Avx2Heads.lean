/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The first five words of eight blocks, from the address of a key and the number of a chain, and the group that they make.
Functions of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Walk

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Hashes
open ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Loops ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Avx2Walk
open ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses

namespace ShrincsProofs.Rust.Avx2Heads

open bitcoin2050_shrincs

/-- A loop that writes the places of an array one after the other, up to `count`. -/
theorem filled_places {item : Type} {length : Std.Usize}
    (body : Array item length × Std.Usize → Result (ControlFlow (Array item length × Std.Usize) (Array item length)))
    (count : Nat) (inside : count ≤ length.val) (good : Nat → item → Prop) (before : Array item length)
    (one_more : ∀ (now : Array item length) (place : Std.Usize), place.val < count → ∃ value, good place.val value ∧
      ∀ next : Std.Usize, place + 1#usize = ok next → body (now, place) = ok (cont (now.set place value, next)))
    (stop : ∀ (now : Array item length) (place : Std.Usize), ¬ place.val < count → body (now, place) = ok (done now)) :
    loop body (before, 0#usize) ⦃ filled => ∀ place, place < count →
      ∃ value, filled.val[place]? = some value ∧ good place value ⦄ := by
  apply loop.spec_decr_nat (fun current => count - current.2.val) (fun current => current.2.val ≤ count ∧
    ∀ place, place < current.2.val → ∃ value, current.1.val[place]? = some value ∧ good place value)
  · rintro ⟨now, place⟩ ⟨small, written⟩
    dsimp only at small written
    by_cases more : place.val < count
    · obtain ⟨value, value_good, goes_on⟩ := one_more now place more
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = place.val + 1 := next_value
      rw [goes_on next next_is, WP.spec_ok]
      refine ⟨⟨by dsimp only; omega, fun other below => ?_⟩, by dsimp only; omega⟩
      dsimp only at below ⊢
      rw [Array.set_val_eq, List.getElem?_set]
      by_cases same : place.val = other
      · refine ⟨value, ?_, same ▸ value_good⟩
        rw [ite_eq_left same, ite_eq_left (by have : now.val.length = length.val := by simp
                                              omega)]
      · rw [ite_eq_right same]
        exact written other (by omega)
    · rw [stop now place more, WP.spec_ok]
      exact fun other below => written other (by omega)
  · exact ⟨Nat.zero_le _, fun place below => absurd below (Nat.not_lt_zero _)⟩

theorem there_is {item : Type} {length : Std.Usize} (values : Array item length) (place : Nat)
    (inside : place < length.val) :
    ∃ value, values.val[place]? = some value := ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩

/-- The words of a head. -/
def headWords (head : Array Std.U32 5#usize) : List Word := head.val.map (·.bv)

theorem headWords_length (head : Array Std.U32 5#usize) : (headWords head).length = 5 := by simp [headWords]

theorem read_word_bytes (word : Array Std.U8 4#usize) :
    bigEndian 4 (core.num.U32.from_be_bytes word).bv.toNat = byteValues word.val := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_elements word
  have small (byte : Std.U8) : byte.val < 256 := byte.bv.isLt
  have s0 := small b0
  have s1 := small b1
  have s2 := small b2
  have s3 := small b3
  rw [Sha256.word_of_four_bytes, wordOfBytes, BitVec.toNat_ofNat]
  simp only [List.foldl_cons, List.foldl_nil, Array.make_val, byteValues, List.map_cons, List.map_nil]
  rw [show (256 * (256 * (256 * (256 * 0 + b0.val) + b1.val) + b2.val) + b3.val) % 2 ^ 32
    = b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val by omega]
  exact bigEndian_of_bytes _ _ _ _ s0 s1 s2 s3

theorem first_words_spec (hashAddress : address.Address) :
    ∃ w0 w1 w2 w3 w4, avx2_tweakable.first_words hashAddress = ok (Array.make 5#usize [w0, w1, w2, w3, w4]) ∧
      wordBytes [w0.bv, w1.bv, w2.bv, w3.bv] = (addressValues hashAddress).take 16 ∧
      bigEndian 4 w4.val = ((addressValues hashAddress).drop 16).take 4 := by
  have bytes_are : (Array.to_slice hashAddress.bytes).val = hashAddress.bytes.val := by simp [Array.to_slice]
  have chunk (place : Std.Usize) (low : place.val < 5) : ∃ word : Array Std.U8 4#usize,
      Slice.index_usize (wholeChunks 4#usize (Array.to_slice hashAddress.bytes)) place = ok word ∧
      byteValues word.val = ((addressValues hashAddress).drop (4 * place.val)).take 4 := by
    have there := List.getElem?_eq_getElem (l := (wholeChunks 4#usize (Array.to_slice hashAddress.bytes)).val)
      (i := place.val) (by rw [wholeChunks_length, bytes_are]; simpa using by omega)
    refine ⟨_, slice_read _ _ _ there, ?_⟩
    rw [wholeChunks_get _ _ _ _ there, bytes_are]
    simp [addressValues, byteValues, List.map_take, List.map_drop]
  obtain ⟨c0, c0_is, b0⟩ := chunk 0#usize (by decide)
  obtain ⟨c1, c1_is, b1⟩ := chunk 1#usize (by decide)
  obtain ⟨c2, c2_is, b2⟩ := chunk 2#usize (by decide)
  obtain ⟨c3, c3_is, b3⟩ := chunk 3#usize (by decide)
  obtain ⟨c4, c4_is, b4⟩ := chunk 4#usize (by decide)
  refine ⟨core.num.U32.from_be_bytes c0, core.num.U32.from_be_bytes c1, core.num.U32.from_be_bytes c2,
    core.num.U32.from_be_bytes c3, core.num.U32.from_be_bytes c4, by
    unfold avx2_tweakable.first_words address.Address.as_bytes avx2_vectors.whole_chunks
    simp only [lift, bind_ok, as_chunks_is 4#usize (Array.to_slice hashAddress.bytes) (by simp), uncurry_apply_pair,
      c0_is, c1_is, c2_is, c3_is, c4_is], ?_, (read_word_bytes c4).trans b4⟩
  simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, read_word_bytes, b0, b1, b2, b3]
  have length := TweakableHashes.addressValues_length hashAddress
  generalize addressValues hashAddress = bytes at length ⊢
  change (bytes.drop (4 * 0)).take 4 ++ ((bytes.drop (4 * 1)).take 4 ++ ((bytes.drop (4 * 2)).take 4
    ++ ((bytes.drop (4 * 3)).take 4 ++ []))) = _
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) by rfl, List.take_add, List.take_add, List.take_add]
  simp [List.drop_drop]

theorem small_on_four (value : Nat) (small : value < 2 ^ 16) : bigEndian 4 value = [0, 0] ++ bigEndian 2 value := by
  rw [bigEndian_four _ (by omega), bigEndian_two]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  omega

theorem four_zeros (value : Nat) (small : value < 2 ^ 32) (zeros : bigEndian 4 value = [0, 0, 0, 0]) : value = 0 := by
  rw [bigEndian_four _ small] at zeros
  simp only [List.cons.injEq, and_true] at zeros
  omega

/-- The head of a chain, for an address whose chain and step are still zero. -/
theorem head_of_chain_spec (hashAddress : address.Address) (number : Std.Usize) (small : number.val < 2 ^ 16)
    (plain : (addressValues hashAddress).drop 14 = List.replicate 8 0) :
    avx2_tweakable.head_of_chain hashAddress number ⦃ head => ∀ step, step < 2 ^ 16 →
      stepAddress (addressValues hashAddress) number.val step = wordBytes (headWords head) ++ bigEndian 2 step ⦄ := by
  obtain ⟨w0, w1, w2, w3, w4, words_are, first_bytes, last_bytes⟩ := first_words_spec hashAddress
  have cast_value : (UScalar.cast .U32 number).val = number.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)
  obtain ⟨raised, raised_is, raised_value⟩ := raised_spec (UScalar.cast .U32 number) (by rw [cast_value]; exact small)
  rw [cast_value] at raised_value
  have last_zero : w4.val = 0 := by
    refine four_zeros _ w4.bv.isLt ?_
    rw [last_bytes, show (16 : Nat) = 14 + 2 by rfl, ← List.drop_drop, plain]
    rfl
  obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (U32.add_spec (x := w4) (y := raised) (by scalar_tac))
  have four_is : avx2_hashes.HEAD_WORDS - 1#usize = ok 4#usize := by
    have five : avx2_hashes.HEAD_WORDS = 5#usize := by simp only [global_simps]
    rw [five]
    exact Avx2Tails.taken_away (by decide) rfl
  unfold avx2_tweakable.head_of_chain
  simp only [words_are, lift, bind_ok, raised_is, four_is,
    array_read (Array.make 5#usize [w0, w1, w2, w3, w4]) 4#usize w4 rfl,
    sum_is, array_write (Array.make 5#usize [w0, w1, w2, w3, w4]) 4#usize w4 sum rfl, WP.spec_ok]
  intro step step_small
  have words : headWords ((Array.make 5#usize [w0, w1, w2, w3, w4]).set 4#usize sum) =
      ([w0.bv, w1.bv, w2.bv, w3.bv] : List Word) ++ ([sum.bv] : List Word) := by
    simp [headWords]
  have sum_bytes : bigEndian 4 sum.bv.toNat = bigEndian 2 number.val ++ [0, 0] := by
    have : sum.bv.toNat = number.val * 2 ^ 16 + 0 := by
      change sum.val = _
      omega
    rw [this, bigEndian_halves _ _ (by omega) small, bigEndian_two 0]
  have sixteen : (addressValues hashAddress).take 16 = (addressValues hashAddress).take 14 ++ [0, 0] := by
    rw [show (16 : Nat) = 14 + 2 by rfl, List.take_add, plain]
    rfl
  rw [words, wordBytes_append, first_bytes, sixteen, stepAddress, small_on_four _ small, small_on_four _ step_small]
  simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, sum_bytes, List.append_assoc, List.append_nil]

/-- The word `place` of the head of a lane, in the table that is turned over. -/
def turned (words : Array (Array Std.U32 8#usize) 5#usize) (place lane : Nat) : Option Std.U32 :=
  words.val[place]?.bind fun row => row.val[lane]?

def headAt (heads : Array (Array Std.U32 5#usize) 8#usize) (lane : Nat) : Array Std.U32 5#usize :=
  heads.val.getD lane (Array.repeat 5#usize 0#u32)

theorem turned_lane_spec (heads : Array (Array Std.U32 5#usize) 8#usize) (words : Array (Array Std.U32 8#usize) 5#usize)
    (lane : Std.Usize) (low : lane.val < 8) :
    avx2_tweakable.group_of_chains_loop0_loop0 heads words lane 0#usize ⦃ after => ∀ place, place < 5 → ∀ other,
      other < 8 →
      turned after place other = if other = lane.val then (headAt heads lane.val).val[place]? else turned words place
        other ⦄ := by
  have five : avx2_hashes.HEAD_WORDS = 5#usize := by simp only [global_simps]
  obtain ⟨head, head_there⟩ := there_is heads lane.val (by simpa using low)
  have head_is : headAt heads lane.val = head := by rw [headAt, List.getD_eq_getElem?_getD, head_there]; rfl
  unfold avx2_tweakable.group_of_chains_loop0_loop0
  apply loop.spec_decr_nat (fun current => 5 - current.2.val) (fun current => current.2.val ≤ 5 ∧
    ∀ place, place < 5 → ∀ other, other < 8 → turned current.1 place other
      = if other = lane.val ∧ place < current.2.val then (headAt heads lane.val).val[place]? else turned words place
        other)
  · rintro ⟨now, place⟩ ⟨small, written⟩
    dsimp only at small written ⊢
    unfold avx2_tweakable.group_of_chains_loop0_loop0.body
    rw [five]
    by_cases more : place.val < 5
    · have below : place < 5#usize := more
      obtain ⟨word, word_there⟩ := there_is head place.val (by simpa using more)
      obtain ⟨row, row_there⟩ := there_is now place.val (by simpa using more)
      obtain ⟨old, old_there⟩ := there_is row lane.val (by simpa using low)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = place.val + 1 := next_value
      simp only [below, ite_true, array_read heads lane _ head_there, array_read head place _ word_there,
        array_read_mut now place _ row_there, array_write row lane _ word old_there, next_is, bind_ok,
          uncurry_apply_pair,
        WP.spec_ok]
      refine ⟨⟨by omega, fun here inside other other_low => ?_⟩, by omega⟩
      have before := written here inside other other_low
      simp only [turned, Array.set_val_eq, List.getElem?_set] at before ⊢
      have five_rows : now.val.length = 5 := by simp
      have eight_places : row.val.length = 8 := by simp
      by_cases same : place.val = here
      · subst same
        rw [ite_eq_left rfl, ite_eq_left (by omega), Option.bind_some, Array.set_val_eq, List.getElem?_set]
        rw [row_there, Option.bind_some] at before
        by_cases this : lane.val = other
        · rw [ite_eq_left this, ite_eq_left (by omega), ite_eq_left ⟨this.symm, by omega⟩, head_is, word_there]
        · rw [ite_eq_right this, before, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right same, before]
        by_cases this : other = lane.val ∧ here < place.val
        · rw [ite_eq_left this, ite_eq_left ⟨this.1, by omega⟩]
        · rw [ite_eq_right this, ite_eq_right (by omega)]
    · have past : ¬ place < 5#usize := more
      simp only [past, ite_false, WP.spec_ok]
      intro here inside other other_low
      rw [written here inside other other_low]
      by_cases this : other = lane.val
      · rw [ite_eq_left ⟨this, by omega⟩, ite_eq_left this]
      · rw [ite_eq_right (fun both => this both.1), ite_eq_right this]
  · refine ⟨Nat.zero_le _, fun place _ other _ => ?_⟩
    rw [ite_eq_right (fun both => Nat.not_lt_zero _ both.2)]

theorem all_turned_spec (heads : Array (Array Std.U32 5#usize) 8#usize)
    (words : Array (Array Std.U32 8#usize) 5#usize) :
    avx2_tweakable.group_of_chains_loop0 heads words 0#usize ⦃ after => ∀ place, place < 5 → ∀ lane, lane < 8 →
      turned after place lane = (headAt heads lane).val[place]? ⦄ := by
  unfold avx2_tweakable.group_of_chains_loop0
  apply loop.spec_decr_nat (fun current => 8 - current.2.val) (fun current => current.2.val ≤ 8 ∧
    ∀ place, place < 5 → ∀ lane, lane < current.2.val → turned current.1 place lane = (headAt heads lane).val[place]?)
  · rintro ⟨now, lane⟩ ⟨small, written⟩
    dsimp only at small written ⊢
    unfold avx2_tweakable.group_of_chains_loop0.body
    rw [lanes_are]
    by_cases more : lane.val < 8
    · have below : lane < 8#usize := more
      obtain ⟨after, after_is, after_are⟩ := value_of_spec (turned_lane_spec heads now lane more)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = lane.val + 1 := next_value
      simp only [below, ite_true, after_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, fun place inside other other_low => ?_⟩, by omega⟩
      rw [after_are place inside other (by omega)]
      by_cases same : other = lane.val
      · rw [ite_eq_left same, same]
      · rw [ite_eq_right same, written place inside other (by omega)]
    · have past : ¬ lane < 8#usize := more
      simp only [past, ite_false, WP.spec_ok]
      exact fun place inside other other_low => written place inside other (by omega)
  · exact ⟨Nat.zero_le _, fun place _ lane below => absurd below (Nat.not_lt_zero _)⟩

theorem group_of_chains_spec (start : HashWords) (from_ : avx2_hashes.Start)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start)
      (heads : Array (Array Std.U32 5#usize) 8#usize) :
    avx2_tweakable.group_of_chains from_ heads ⦃ group =>
      ReadyFor start (fun lane => headWords (headAt heads lane)) group ⦄ := by
  obtain ⟨words, words_are, entry⟩ := value_of_spec
    (all_turned_spec heads (Array.repeat 5#usize (Array.repeat 8#usize 0#u32)))
  have row (place : Std.Usize) (low : place.val < 5) : ∃ numbers register, Array.index_usize words place = ok numbers ∧
      avx2_vectors.load_words numbers = ok register ∧
      Each register fun lane => (headWords (headAt heads lane)).getD place.val 0 := by
    obtain ⟨numbers, there⟩ := there_is words place.val (by simpa using low)
    obtain ⟨register, register_is, each⟩ := value_of_spec (load_words_each numbers)
    refine ⟨numbers, register, array_read _ _ _ there, register_is, fun lane small => ?_⟩
    have known := entry place.val low lane small
    rw [turned, there, Option.bind_some] at known
    obtain ⟨value, value_there⟩ := there_is numbers lane (by simpa using small)
    rw [value_there] at known
    rw [each lane small]
    simp only [headWords, List.getD_eq_getElem?_getD, List.getElem?_map, ← known, value_there, Option.map_some,
      Option.getD_some]
  obtain ⟨n0, r0, n0_is, r0_is, e0⟩ := row 0#usize (by decide)
  obtain ⟨n1, r1, n1_is, r1_is, e1⟩ := row 1#usize (by decide)
  obtain ⟨n2, r2, n2_is, r2_is, e2⟩ := row 2#usize (by decide)
  obtain ⟨n3, r3, n3_is, r3_is, e3⟩ := row 3#usize (by decide)
  obtain ⟨n4, r4, n4_is, r4_is, e4⟩ := row 4#usize (by decide)
  unfold avx2_tweakable.group_of_chains
  simp only [words_are, n0_is, n1_is, n2_is, n3_is, n4_is, r0_is, r1_is, r2_is, r3_is, r4_is, bind_ok]
  refine group_is_ready start from_ _ _ start_is fun t low => ?_
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- The group of eight chains of one key, from the numbers of the chains. -/
theorem chains_ready_spec (start : HashWords) (from_ : avx2_hashes.Start)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start) (hashAddress : address.Address)
    (plain : (addressValues hashAddress).drop 14 = List.replicate 8 0) (numbers : Array Std.Usize 8#usize)
    (chain : Nat → Nat) (small : ∀ place, chain place < 2 ^ 16)
    (numbers_are : ∀ place, place < 8 → ∃ number, numbers.val[place]? = some number ∧ number.val = chain place) :
    ∃ heads group, avx2_tweakable.heads_of_one_key hashAddress numbers = ok heads ∧
      avx2_tweakable.group_of_chains from_ heads = ok group ∧
      ReadyFor start (fun lane => headWords (headAt heads lane)) group ∧
      ∀ place, place < 8 → ∀ step, step < 2 ^ 16 → stepAddress (addressValues hashAddress) (chain place) step
        = wordBytes (headWords (headAt heads place)) ++ bigEndian 2 step := by
  have all : avx2_tweakable.heads_of_one_key hashAddress numbers ⦃ heads => ∀ place, place < 8 →
      ∃ head, heads.val[place]? = some head ∧ ∀ step, step < 2 ^ 16 → stepAddress (addressValues hashAddress)
        (chain place) step
        = wordBytes (headWords head) ++ bigEndian 2 step ⦄ := by
    unfold avx2_tweakable.heads_of_one_key avx2_tweakable.heads_of_one_key_loop
    refine filled_places _ 8 (Nat.le_refl _) (fun place head => ∀ step, step < 2 ^ 16 →
      stepAddress (addressValues hashAddress) (chain place) step = wordBytes (headWords head) ++ bigEndian 2 step) _ ?_
        ?_
    · intro now place more
      obtain ⟨number, there, number_value⟩ := numbers_are place.val more
      obtain ⟨head, head_is, head_bytes⟩ := value_of_spec (head_of_chain_spec hashAddress number
        (by rw [number_value]; exact small _) plain)
      obtain ⟨old, old_there⟩ := there_is now place.val (by simpa using more)
      refine ⟨head, number_value ▸ head_bytes, fun next next_is => ?_⟩
      have below : place < 8#usize := more
      simp only [avx2_tweakable.heads_of_one_key_loop.body, lanes_are, below, ite_true,
        array_read numbers place _ there,
        head_is, array_write now place _ head old_there, next_is, bind_ok]
    · intro now place none
      have past : ¬ place < 8#usize := none
      simp only [avx2_tweakable.heads_of_one_key_loop.body, lanes_are, past, ite_false]
  obtain ⟨heads, heads_are, each⟩ := value_of_spec all
  obtain ⟨group, group_is, ready⟩ := value_of_spec (group_of_chains_spec start from_ start_is heads)
  refine ⟨heads, group, heads_are, group_is, ready, fun place inside step step_small => ?_⟩
  obtain ⟨head, there, bytes⟩ := each place inside
  rw [headAt, List.getD_eq_getElem?_getD, there]
  exact bytes step step_small

end ShrincsProofs.Rust.Avx2Heads
