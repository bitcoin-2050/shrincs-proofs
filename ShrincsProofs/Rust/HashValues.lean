/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The hash values of a signature or of a key (`src/hash_values.rs`), as Aeneas translated them: read from the bytes,
and put side by side again. With what the numbers of a signature are worth.
-/
import ShrincsProofs.Rust.Chains

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains

namespace ShrincsProofs.Rust.HashValues

open bitcoin2050_shrincs

/-! ## Numbers and pieces -/

theorem fromBytes_append (first second : List Nat) :
    fromBytes (first ++ second) = 256 ^ second.length * fromBytes first + fromBytes second := by
  unfold fromBytes
  rw [List.foldl_append]
  generalize first.foldl (fun value byte => 256 * value + byte) 0 = start
  induction second generalizing start with
  | nil => simp
  | cons byte others induction_hypothesis =>
    rw [List.foldl_cons, induction_hypothesis, List.foldl_cons, induction_hypothesis (256 * 0 + byte),
      List.length_cons]
    ring

/-- Reading back what `to_bytes` wrote. -/
theorem fromBytes_bigEndian (count value : Nat) : fromBytes (bigEndian count value) = value % 256 ^ count := by
  induction count with
  | zero => simp [bigEndian, fromBytes, Nat.mod_one]
  | succ count induction_hypothesis =>
    have next : bigEndian (count + 1) value = [value / 256 ^ count % 256] ++ bigEndian count value := by
      simp [bigEndian, List.range_succ]
    rw [next, fromBytes_append, bigEndian_length, induction_hypothesis]
    simp only [fromBytes, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]

/-- One piece of a list cut into pieces of the same size. -/
theorem piece_of_flatten (pieces : List (List Nat)) (size place : Nat) (same : ∀ piece ∈ pieces, piece.length = size)
    (inside : place < pieces.length) :
    (pieces.flatten.drop (place * size)).take size = pieces.getD place [] := by
  induction pieces generalizing place with
  | nil => simp at inside
  | cons first others induction_hypothesis =>
    have first_length := same first List.mem_cons_self
    cases place with
    | zero =>
      rw [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.take_left' first_length]
      rfl
    | succ place =>
      have further : (place + 1) * size = first.length + place * size := by rw [first_length]; ring
      rw [List.flatten_cons, further, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left,
        induction_hypothesis place (fun piece member => same piece (List.mem_cons_of_mem _ member))
          (by simpa using inside)]
      rfl

/-! ## Read from bytes -/

theorem slice_length (bytes : List Nat) (first last : Nat) (inside : last ≤ bytes.length) :
    (slice bytes first last).length = last - first := by
  rw [slice, List.length_take, List.length_drop]; omega

/-- **`hash_value_at` reads the 16 bytes that start at a place.** -/
theorem hash_value_at_spec (bytes : Slice Std.U8) (firstByte : Std.Usize) (inside : firstByte.val + 16 ≤ bytes.length) :
    hash_values.hash_value_at bytes firstByte ⦃ value =>
      byteValues value.val = slice (byteValues bytes.val) firstByte.val (firstByte.val + 16) ⦄ := by
  have hash_bytes := hash_size
  have bytes_bound : bytes.length ≤ Usize.max := by scalar_tac
  obtain ⟨stop, stop_is, stop_value⟩ := value_of_spec (Usize.add_spec (x := firstByte) (y := params.HASH_SIZE_BYTES)
    (by rw [hash_bytes]; omega))
  have stop_at : stop.val = firstByte.val + 16 := by rw [stop_value, hash_bytes]
  obtain ⟨range, range_is, range_length, range_values⟩ := value_of_spec (read_range bytes firstByte stop (by omega)
    (by omega))
  have copied := copy_same_length (Array.to_slice (Array.repeat 16#usize 0#u8)) range
    (by rw [range_length]; simp [Array.to_slice]; omega)
  unfold hash_values.hash_value_at
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair, stop_is, range_is, copied, WP.spec_ok]
  rw [Array.from_slice_val _ _ (by have : range.val.length = range.length := rfl; simp; omega), range_values, stop_at]
  rfl

/-- **`hash_values` reads the values one after the other.** -/
theorem hash_values_spec (COUNT : Std.Usize) (bytes : Slice Std.U8) (inside : 16 * COUNT.val ≤ bytes.length) :
    hash_values.hash_values COUNT bytes ⦃ values =>
      ∀ index, index < COUNT.val → valueOf (Array.to_slice values) index
        = slice (byteValues bytes.val) (index * 16) ((index + 1) * 16) ⦄ := by
  have hash_bytes := hash_size
  unfold hash_values.hash_values hash_values.hash_values_loop
  apply loop.spec_decr_nat (fun current => COUNT.val - current.2.val)
    (fun current => current.2.val ≤ COUNT.val ∧ ∀ index, index < current.2.val →
      valueOf (Array.to_slice current.1) index = slice (byteValues bytes.val) (index * 16) ((index + 1) * 16))
  · rintro ⟨current, index⟩ ⟨index_low, read⟩
    unfold hash_values.hash_values_loop.body
    dsimp only at index_low read ⊢
    split
    · rename_i below
      have index_inside : index.val < COUNT.val := below
      step as ⟨ firstByte, firstByte_is ⟩
      have first_at : firstByte.val = index.val * 16 := by rw [firstByte_is, hash_bytes, Nat.mul_comm]
      apply WP.spec_bind (hash_value_at_spec bytes firstByte (by omega))
      intro value value_is
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Array.update_spec current index value
        (by simpa using index_inside))
      simp only [updated_is, bind_ok]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, fun other other_below => ?_, by omega⟩
      have slice_of_updated : Array.to_slice updated = (Array.to_slice current).set index value := by
        rw [updated_value]
        apply Slice.ext
        simp [Array.to_slice]
      rw [slice_of_updated, value_written _ _ _ _ (by simpa [Array.to_slice] using index_inside)]
      split
      · rename_i here
        rw [value_is, first_at, ← here, show (index.val + 1) * 16 = index.val * 16 + 16 by ring]
      · exact read other (by omega)
    · rename_i not_below
      have all : index.val = COUNT.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← all]
      exact read
  · exact ⟨by simp, fun index below => absurd below (by simp)⟩

/-! ## Side by side -/

/-- The bytes of hash values, one after the other. -/
def joinedValues (values : List (Array Std.U8 16#usize)) : List Nat := (values.map outputValues).flatten

theorem outputValues_length (value : Array Std.U8 16#usize) : (outputValues value).length = 16 :=
  byteValues_array_length value

theorem joinedValues_length (values : List (Array Std.U8 16#usize)) : (joinedValues values).length = 16 * values.length := by
  induction values with
  | nil => rfl
  | cons first others induction_hypothesis =>
    unfold joinedValues at induction_hypothesis ⊢
    rw [List.map_cons, List.flatten_cons, List.length_append, outputValues_length, induction_hypothesis,
      List.length_cons]
    ring

/-- **`joined_values` puts them one after the other.** -/
theorem joined_values_spec {COUNT : Std.Usize} (SIZE_BYTES : Std.Usize) (values : Array (Array Std.U8 16#usize) COUNT)
    (size : SIZE_BYTES.val = 16 * COUNT.val) :
    hash_values.joined_values SIZE_BYTES values ⦃ result => byteValues result.val = joinedValues values.val ⦄ := by
  have hash_bytes := hash_size
  have value_count : values.val.length = COUNT.val := by simp
  unfold hash_values.joined_values
  obtain ⟨product, product_is, product_value⟩ := value_of_spec (Usize.mul_spec (x := params.HASH_SIZE_BYTES) (y := COUNT)
    (by rw [hash_bytes]; scalar_tac))
  have wrapped : Std.Usize.wrapping_mul params.HASH_SIZE_BYTES COUNT = SIZE_BYTES := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq, hash_bytes, ← size]
    exact Nat.mod_eq_of_lt SIZE_BYTES.hSize
  simp only [product_is, bind_ok, lift, massert, wrapped, ↓reduceIte]
  unfold hash_values.joined_values_loop
  apply loop.spec_decr_nat (fun current => COUNT.val - current.2.val)
    (fun current => current.2.val ≤ COUNT.val ∧ byteValues current.1.val
      = joinedValues (values.val.take current.2.val) ++ List.replicate (SIZE_BYTES.val - 16 * current.2.val) 0)
  · rintro ⟨current, index⟩ ⟨index_low, written⟩
    unfold hash_values.joined_values_loop.body
    dsimp only at index_low written ⊢
    split
    · rename_i below
      have inside : index.val < COUNT.val := below
      step as ⟨ firstByte, firstByte_is ⟩
      have first_at : firstByte.val = 16 * index.val := by rw [firstByte_is, hash_bytes]
      step as ⟨ stop, stop_is ⟩
      have stop_at : stop.val = 16 * index.val + 16 := by rw [stop_is, hash_bytes, first_at]
      have written_length : (joinedValues (values.val.take index.val)).length = 16 * index.val := by
        rw [joinedValues_length, List.length_take]; omega
      obtain ⟨⟨lent, giveBack⟩, lent_is, lent_length, given⟩ := value_of_spec (write_after current firstByte stop _ _
        written (by omega) (by omega) (by omega))
      dsimp only at lent_length given
      obtain ⟨value, value_is, value_read⟩ := element_read values index inside
      have value_slice : (Array.to_slice value).length = 16 := by simp [Array.to_slice]
      have copied := copy_same_length lent (Array.to_slice value) (by omega)
      simp only [lent_is, value_is, copied, bind_ok, lift, uncurry_apply_pair]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, ?_, by omega⟩
      have taken : values.val.take (index.val + 1) = values.val.take index.val ++ [value] := by
        rw [List.take_add_one, value_read]
        rfl
      rw [given _ (by omega), to_slice_values, next_is, taken]
      have room : stop.val - firstByte.val = 16 := by omega
      have left : SIZE_BYTES.val - 16 * index.val - 16 = SIZE_BYTES.val - 16 * (index.val + 1) := by omega
      rw [room, List.drop_replicate, left]
      simp [joinedValues, outputValues]
    · rename_i not_below
      have all : index.val = COUNT.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [written, all, List.take_of_length_le (by omega), size]
      simp
  · refine ⟨by simp, ?_⟩
    simp only [byteValues, Array.repeat_val, List.map_replicate]
    simp [joinedValues]

theorem joinedValues_of_slice (values : Slice (Array Std.U8 16#usize)) :
    joinedValues values.val = ((List.range values.length).map (valueOf values)).flatten := by
  unfold joinedValues
  congr 1
  apply List.ext_getElem
  · simp [Slice.length]
  · intro place first_inside second_inside
    have inside : place < values.val.length := by simpa using first_inside
    simp [valueOf, List.getD_eq_getElem?_getD, inside]

end ShrincsProofs.Rust.HashValues
