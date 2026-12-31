/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The addresses of the Rust crate (`src/address.rs`), as Aeneas translated them: the 22 bytes of `Address.pack`
of BIP 363, for each type the stateful path uses.
-/
import ShrincsProofs.Spec.Addresses
import ShrincsProofs.Rust.Copies

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies

namespace ShrincsProofs.Rust.Addresses

open bitcoin2050_shrincs

/-- Bytes written right after those already there. -/
theorem write_after {length : Std.Usize} (values : Array Std.U8 length) (start stop : Std.Usize)
    (before after : List Nat) (values_are : byteValues values.val = before ++ after)
    (before_length : before.length = start.val) (ordered : start.val ≤ stop.val) (inside : stop.val ≤ length.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) values { start := start, «end» := stop }
      ⦃ lent => lent.1.length = stop.val - start.val ∧
        ∀ source : Slice Std.U8, source.length = stop.val - start.val →
          byteValues (lent.2 source).val
            = before ++ byteValues source.val ++ after.drop (stop.val - start.val) ⦄ := by
  apply WP.spec_mono (write_range values start stop ordered inside)
  rintro lent ⟨lent_length, written⟩
  refine ⟨lent_length, fun source source_length => ?_⟩
  rw [written source source_length, values_are, ← before_length, List.take_left, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append]

/-- One byte written right after those already there. -/
theorem update_after {length : Std.Usize} (values : Array Std.U8 length) (place : Std.Usize) (value : Std.U8)
    (before after : List Nat) (values_are : byteValues values.val = before ++ after)
    (before_length : before.length = place.val) (inside : place.val < length.val) :
    Array.update values place value ⦃ changed =>
      byteValues changed.val = before ++ [value.val] ++ after.drop 1 ⦄ := by
  apply WP.spec_mono (Array.update_spec values place value (by simpa using inside))
  rintro changed rfl
  have values_length : (before ++ after).length = length.val := by
    rw [← values_are, byteValues_length]; simp
  rw [List.length_append] at values_length
  have mapped : byteValues (values.set place value).val = (before ++ after).set place.val value.val := by
    rw [← values_are]; simp [byteValues, List.map_set]
  rw [mapped, ← before_length, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  cases after with
  | nil => simp at values_length; omega
  | cons first others => simp

theorem to_slice_values {length : Std.Usize} (values : Array Std.U8 length) :
    byteValues (Array.to_slice values).val = byteValues values.val := by simp [Array.to_slice]

/-- The bytes of an address. -/
def addressValues (address : address.Address) : List Nat := byteValues address.bytes.val

theorem pack_spec (addressPrefix : address.AddressPrefix) (addressType : address.AddressType)
    (payload : address.Payload) :
    address.Address.pack addressPrefix addressType payload ⦃ result =>
      addressValues result = packAddress addressPrefix.height.val addressPrefix.index.val
        (read_discriminant addressType : Std.U8).val payload.first.val payload.second.val payload.third.val ⦄ := by
  have index_offset : address.INDEX_OFFSET.val = 1 := by simp [address.INDEX_OFFSET]
  have type_offset : address.TYPE_OFFSET.val = 9 := by simp [address.TYPE_OFFSET]
  have first_offset : address.FIRST_WORD_OFFSET.val = 10 := by simp [address.FIRST_WORD_OFFSET]
  have chain_offset : address.CHAIN_INDEX_OFFSET.val = 14 := by simp [address.CHAIN_INDEX_OFFSET]
  have hash_offset : address.HASH_INDEX_OFFSET.val = 18 := by simp [address.HASH_INDEX_OFFSET]
  have address_size : params.ADDRESS_SIZE_BYTES.val = 22 := by simp [params.ADDRESS_SIZE_BYTES]
  -- The height, then twenty-one zeros.
  obtain ⟨started, started_is, started_values⟩ := value_of_spec
    (Array.update_spec (Array.repeat 22#usize 0#u8) 0#usize addressPrefix.height (by simp))
  have started_bytes : byteValues started.val = bigEndian 1 addressPrefix.height.val ++ List.replicate 21 0 := by
    rw [started_values]
    simp [byteValues, Array.repeat, bigEndian, List.replicate, List.range, List.range.loop]
  obtain ⟨⟨lent1, back1⟩, lent1_is, lent1_length, written1⟩ := value_of_spec (write_after started
    address.INDEX_OFFSET address.TYPE_OFFSET _ _ started_bytes (by rw [bigEndian_length, index_offset]) (by omega)
    (by simp [type_offset]))
  have index_length : (Array.to_slice (core.num.U64.to_be_bytes addressPrefix.index)).length = 8 := by
    simp [Array.to_slice]
  have with_index := written1 (Array.to_slice (core.num.U64.to_be_bytes addressPrefix.index)) (by omega)
  rw [to_slice_values, u64_bytes] at with_index
  obtain ⟨typed, typed_is, typed_bytes⟩ := value_of_spec (update_after _ address.TYPE_OFFSET
    (UScalar.cast .U8 (read_discriminant addressType : Std.U8)) _ _ with_index
    (by simp [bigEndian_length, type_offset]) (by simp [type_offset]))
  obtain ⟨⟨lent2, back2⟩, lent2_is, lent2_length, written2⟩ := value_of_spec (write_after typed
    address.FIRST_WORD_OFFSET address.CHAIN_INDEX_OFFSET _ _ typed_bytes
    (by simp [bigEndian_length, first_offset]) (by omega) (by simp [chain_offset]))
  have word_length : ∀ word : Std.U32, (Array.to_slice (core.num.U32.to_be_bytes word)).length = 4 := by
    simp [Array.to_slice]
  have with_first := written2 (Array.to_slice (core.num.U32.to_be_bytes payload.first)) (by rw [word_length]; omega)
  rw [to_slice_values, u32_bytes] at with_first
  obtain ⟨⟨lent3, back3⟩, lent3_is, lent3_length, written3⟩ := value_of_spec (write_after _
    address.CHAIN_INDEX_OFFSET address.HASH_INDEX_OFFSET _ _ with_first
    (by simp [bigEndian_length, chain_offset]) (by omega) (by simp [hash_offset]))
  have with_second := written3 (Array.to_slice (core.num.U32.to_be_bytes payload.second)) (by rw [word_length]; omega)
  rw [to_slice_values, u32_bytes] at with_second
  obtain ⟨⟨lent4, back4⟩, lent4_is, lent4_length, written4⟩ := value_of_spec (write_after _
    address.HASH_INDEX_OFFSET params.ADDRESS_SIZE_BYTES _ _ with_second
    (by simp [bigEndian_length, hash_offset]) (by omega) (by simp [address_size]))
  have with_third := written4 (Array.to_slice (core.num.U32.to_be_bytes payload.third)) (by rw [word_length]; omega)
  rw [to_slice_values, u32_bytes] at with_third
  dsimp only at *
  have copy1 := copy_same_length lent1 (Array.to_slice (core.num.U64.to_be_bytes addressPrefix.index)) (by omega)
  have copy2 := copy_same_length lent2 (Array.to_slice (core.num.U32.to_be_bytes payload.first))
    (by rw [word_length]; omega)
  have copy3 := copy_same_length lent3 (Array.to_slice (core.num.U32.to_be_bytes payload.second))
    (by rw [word_length]; omega)
  have copy4 := copy_same_length lent4 (Array.to_slice (core.num.U32.to_be_bytes payload.third))
    (by rw [word_length]; omega)
  unfold address.Address.pack
  simp only [lift, bind_ok, uncurry_apply_pair, started_is, lent1_is, copy1, typed_is, lent2_is, copy2, lent3_is, copy3, lent4_is, copy4,
    WP.spec_ok]
  have type_byte : [(UScalar.cast .U8 (read_discriminant addressType : Std.U8)).val]
      = bigEndian 1 (read_discriminant addressType : Std.U8).val := by
    have low : (read_discriminant addressType : Std.U8).val < 256 := by scalar_tac
    simp [bigEndian, List.range, List.range.loop]
  rw [addressValues, with_third, type_byte]
  simp [packAddress, index_offset, type_offset, first_offset, chain_offset, hash_offset, address_size]

/-! ## The types of the stateful path -/

theorem wots_c_hash_spec (node : address.AddressPrefix) (chainIndex : Std.U32) :
    address.Address.wots_c_hash node chainIndex ⦃ result =>
      addressValues result = wotsCHashAddress node.height.val node.index.val chainIndex.val 0 ⦄ := by
  unfold address.Address.wots_c_hash
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem wots_c_public_key_spec (node : address.AddressPrefix) :
    address.Address.wots_c_public_key node ⦃ result =>
      addressValues result = wotsCPublicKeyAddress node.height.val node.index.val ⦄ := by
  unfold address.Address.wots_c_public_key address.Payload.UNUSED
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem wots_c_grind_spec (node : address.AddressPrefix) :
    address.Address.wots_c_grind node ⦃ result =>
      addressValues result = wotsCGrindAddress node.height.val node.index.val ⦄ := by
  unfold address.Address.wots_c_grind address.Payload.UNUSED
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

theorem fxmss_tree_spec (node : address.AddressPrefix) :
    address.Address.fxmss_tree node ⦃ result =>
      addressValues result = fxmssTreeAddress node.height.val node.index.val ⦄ := by
  unfold address.Address.fxmss_tree address.Payload.UNUSED
  exact WP.spec_mono (pack_spec _ _ _) fun result result_is => result_is

/-- Another chain index in the second word: the first 14 bytes and the last 4 stay. -/
theorem with_chain_index_spec (start : address.Address) (chainIndex : Std.U32) :
    address.Address.with_chain_index start chainIndex ⦃ result =>
      addressValues result = (addressValues start).take 14 ++ bigEndian 4 chainIndex.val
        ++ (addressValues start).drop 18 ⦄ := by
  have chain_offset : address.CHAIN_INDEX_OFFSET.val = 14 := by simp [address.CHAIN_INDEX_OFFSET]
  have hash_offset : address.HASH_INDEX_OFFSET.val = 18 := by simp [address.HASH_INDEX_OFFSET]
  obtain ⟨⟨lent, giveBack⟩, lent_is, lent_length, written⟩ := value_of_spec (write_range start.bytes
    address.CHAIN_INDEX_OFFSET address.HASH_INDEX_OFFSET (by omega) (by simp [hash_offset]))
  have word_length : (Array.to_slice (core.num.U32.to_be_bytes chainIndex)).length = 4 := by simp [Array.to_slice]
  have with_chain := written (Array.to_slice (core.num.U32.to_be_bytes chainIndex)) (by rw [word_length]; omega)
  rw [to_slice_values, u32_bytes, chain_offset, hash_offset] at with_chain
  dsimp only at *
  have copied := copy_same_length lent (Array.to_slice (core.num.U32.to_be_bytes chainIndex))
    (by rw [word_length]; omega)
  unfold address.Address.with_chain_index
  simp only [lift, bind_ok, uncurry_apply_pair, lent_is, copied, WP.spec_ok]
  exact with_chain

/-- The address of a chain is that of its key with its index. -/
theorem with_chain_index_of_wots_c (start : address.Address) (chainIndex : Std.U32) (height index before : Nat)
    (start_is : addressValues start = wotsCHashAddress height index before 0) :
    address.Address.with_chain_index start chainIndex ⦃ result =>
      addressValues result = wotsCHashAddress height index chainIndex.val 0 ⦄ := by
  apply WP.spec_mono (with_chain_index_spec start chainIndex)
  intro result result_is
  rw [result_is, start_is]
  have shorter : ∀ (limit count value : Nat), count ≤ limit → (bigEndian count value).take limit = bigEndian count value :=
    fun limit count value enough => List.take_of_length_le (by rw [bigEndian_length]; exact enough)
  simp [wotsCHashAddress, packAddress, List.take_append, List.drop_append, bigEndian_length, shorter]

end ShrincsProofs.Rust.Addresses
