/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The digest a stateless signature signs (`src/message_digest.rs`), as Aeneas translated it: `H_msg_sl` of the BIP,
then `slh_dsa_digest_message`, which cuts it into the FORS digest, the index of a tree and the index of a leaf.
-/
import ShrincsProofs.Rust.HashValues
import ShrincsProofs.Rust.MessageDigest
import ShrincsProofs.Rust.Signature

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.Sha256Stream ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.MessageDigest

namespace ShrincsProofs.Rust.StatelessDigest

open bitcoin2050_shrincs

/-! ## `H_msg_sl` -/

/-- **`stateless_message_digest` is `H_msg_sl` of the BIP**, for every message whose hash FIPS 180-4 allows. -/
theorem stateless_message_digest_spec (hashing : engine.HashEngine) (key : message_digest.DigestKey)
    (message : message_digest.BoundMessage) (allowed : 48 + (boundValues message).length < 2 ^ 61) :
    message_digest.stateless_message_digest hashing key message ⦃ result =>
      byteValues result.1.val = statelessMessageDigest (byteValues key.randomizer.val)
        (byteValues key.public_seed.val) (byteValues key.root.val) (boundValues message) ⦄ := by
  have start_length : (keyStart key).length = 32 := by
    rw [keyStart, List.length_append, hash_value_length, hash_value_length]
  have counter_is : byteValues message_digest.MGF1_FIRST_COUNTER.val = zeros 4 := by
    simp [message_digest.MGF1_FIRST_COUNTER, byteValues, zeros, List.replicate]
  unfold message_digest.stateless_message_digest
  apply WP.spec_bind (stream_of_the_key_spec hashing key)
  rintro ⟨inner0, hashing1⟩ inner0_is
  simp only [uncurry_apply_pair, lift, bind_ok]
  apply WP.spec_bind (update_spec inner0 hashing1 _ _ inner0_is)
  rintro ⟨inner1, hashing2⟩ inner1_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (absorb_into_spec message inner1 hashing2 _ inner1_is)
  rintro ⟨inner2, hashing3⟩ inner2_is
  simp only [uncurry_apply_pair]
  dsimp only at inner2_is
  rw [to_slice_values] at inner2_is
  apply WP.spec_bind (finalize_spec inner2 hashing3 _ inner2_is
    (by rw [List.length_append, List.length_append, start_length, hash_value_length]; omega))
  rintro ⟨inner, hashing4⟩ inner_is
  simp only [uncurry_apply_pair]
  dsimp only at inner_is
  apply WP.spec_bind (stream_of_the_key_spec hashing4 key)
  rintro ⟨outer0, hashing5⟩ outer0_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec outer0 hashing5 _ _ outer0_is)
  rintro ⟨outer1, hashing6⟩ outer1_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec outer1 hashing6 _ _ outer1_is)
  rintro ⟨outer2, hashing7⟩ outer2_is
  simp only [uncurry_apply_pair]
  dsimp only at outer2_is
  rw [to_slice_values, to_slice_values, counter_is, inner_is] at outer2_is
  apply WP.spec_mono (finalize_spec outer2 hashing7 _ outer2_is
    (by
      have digest_length : (sha256 (keyStart key ++ byteValues key.root.val ++ boundValues message)).length = 32 := by
        rw [← inner_is, byteValues_length]; exact inner.property
      rw [List.length_append, List.length_append, start_length, digest_length, zeros, List.length_replicate]
      norm_num))
  rintro ⟨digest, hashing8⟩ digest_is
  dsimp only at digest_is ⊢
  rw [digest_is]
  simp only [statelessMessageDigest, keyStart, List.append_assoc]

/-! ## The sizes of the three parts -/

theorem layer_count : params.SPHX_LAYER_COUNT.val = 5 := by simp [params.SPHX_LAYER_COUNT]
theorem tree_height : params.SPHX_XMSS_HEIGHT.val = 9 := by simp [params.SPHX_XMSS_HEIGHT]
theorem fors_height : params.SPHX_FORS_HEIGHT.val = 13 := by simp [params.SPHX_FORS_HEIGHT]
theorem fors_count : params.SPHX_FORS_COUNT.val = 10 := by simp [params.SPHX_FORS_COUNT]

/-- A 32-bit number read as an index of memory. -/
theorem small_cast (value : Std.U32) (small : value.val < 2 ^ 16) : (UScalar.cast .Usize value).val = value.val := by
  have wide : 65535 < 2 ^ UScalarTy.Usize.numBits := by simpa using (65535#usize : Std.Usize).hBounds
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem tree_index_bits_spec : params.SPHX_TREE_INDEX_BITS ⦃ bits => bits.val = 36 ⦄ := by
  have layers := layer_count
  have height := tree_height
  have wide : (UScalar.cast .U32 params.SPHX_LAYER_COUNT).val = 5 := by
    rw [UScalar.cast_val_eq, layers]
    rfl
  unfold params.SPHX_TREE_INDEX_BITS
  simp only [lift, bind_ok]
  step as ⟨ below_the_root, below_the_root_is ⟩
  apply WP.spec_mono (U32.mul_spec (by rw [height]; scalar_tac))
  intro bits bits_are
  rw [bits_are, height]
  omega

theorem tree_index_size_spec : params.SPHX_DIGEST_TREE_INDEX_SIZE_BYTES ⦃ size => size.val = 5 ⦄ := by
  unfold params.SPHX_DIGEST_TREE_INDEX_SIZE_BYTES params.ceildiv
  apply WP.spec_bind tree_index_bits_spec
  intro bits bits_are
  simp only [lift, bind_ok]
  apply WP.spec_mono (Signature.bytes_of_bits_spec _)
  intro size size_is
  rw [size_is, small_cast bits (by omega), bits_are]

theorem leaf_index_size_spec : params.SPHX_DIGEST_LEAF_INDEX_SIZE_BYTES ⦃ size => size.val = 2 ⦄ := by
  have height := tree_height
  unfold params.SPHX_DIGEST_LEAF_INDEX_SIZE_BYTES params.ceildiv
  simp only [lift, bind_ok]
  apply WP.spec_mono (Signature.bytes_of_bits_spec _)
  intro size size_is
  rw [size_is, small_cast _ (by omega), height]

theorem fors_digest_size_spec : params.FORS_DIGEST_SIZE_BYTES ⦃ size => size.val = 17 ⦄ := by
  have height := fors_height
  have count := fors_count
  have wide := small_cast params.SPHX_FORS_HEIGHT (by omega)
  unfold params.FORS_DIGEST_SIZE_BYTES params.ceildiv
  simp only [lift, bind_ok]
  apply WP.spec_bind (Usize.mul_spec (x := params.SPHX_FORS_COUNT) (y := UScalar.cast .Usize params.SPHX_FORS_HEIGHT)
    (by rw [count, wide, height]; scalar_tac))
  intro bits bits_are
  apply WP.spec_mono (Signature.bytes_of_bits_spec _)
  intro size size_is
  rw [size_is, bits_are, count, wide, height]

theorem digest_prefix_size_spec : params.SPHX_DIGEST_PREFIX_SIZE_BYTES ⦃ size => size.val = 24 ⦄ := by
  unfold params.SPHX_DIGEST_PREFIX_SIZE_BYTES
  apply WP.spec_bind fors_digest_size_spec
  intro forsSize forsSize_is
  apply WP.spec_bind tree_index_size_spec
  intro treeSize treeSize_is
  step as ⟨ both, both_is ⟩
  apply WP.spec_bind leaf_index_size_spec
  intro leafSize leafSize_is
  step as ⟨ size, size_is ⟩
  omega

/-! ## The indexes -/

/-- The big-endian number of at most eight bytes. -/
theorem big_endian_value_spec (bytes : Slice Std.U8) (short : bytes.length ≤ 8) :
    message_digest.big_endian_value bytes ⦃ value => value.val = fromBytes (byteValues bytes.val) ⦄ := by
  unfold message_digest.big_endian_value message_digest.big_endian_value_loop
  apply loop.spec_decr_nat (fun current => bytes.length - current.2.val)
    (fun current => current.2.val ≤ bytes.length ∧ current.1.val < 256 ^ current.2.val ∧
      current.1.val = fromBytes ((byteValues bytes.val).take current.2.val))
  · rintro ⟨current, position⟩ ⟨position_low, small, read⟩
    unfold message_digest.big_endian_value_loop.body
    dsimp only at position_low small read ⊢
    split
    · rename_i below
      have inside : position.val < bytes.length := by scalar_tac
      obtain ⟨byte, byte_is, byte_value⟩ := Chains.byte_read bytes position inside
      have byte_small : byte.val < 256 := by scalar_tac
      have power : 256 ^ position.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      have shifted_small : current.val * 256 < 2 ^ 64 := by omega
      step as ⟨ shifted, shifted_is, shifted_bits ⟩
      have shifted_value : shifted.val = current.val * 256 := by
        rw [shifted_is, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using shifted_small)
      have wide : (core.convert.num.FromU64U8.from byte).val = byte.val := by simp
      simp only [byte_is, bind_ok, lift]
      step as ⟨ next, next_is ⟩
      have joined : (shifted ||| core.convert.num.FromU64U8.from byte).val = 256 * current.val + byte.val := by
        rw [UScalar.val_or, wide, shifted_value, show current.val * 256 = 2 ^ 8 * current.val by ring,
          ← Nat.two_pow_add_eq_or_of_lt (by omega)]
      have taken : (byteValues bytes.val).take (position.val + 1)
          = (byteValues bytes.val).take position.val ++ [byte.val] := by
        have inside_values : position.val < (byteValues bytes.val).length := by rw [byteValues_length]; exact inside
        rw [List.take_add_one, byte_value, List.getElem?_eq_getElem inside_values, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem inside_values]
        rfl
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [joined, next_is, Nat.pow_succ]
        omega
      · rw [joined, next_is, taken, fromBytes_append, ← read]
        simp [fromBytes]
    · rename_i not_below
      have all : position.val = bytes.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [read, all, List.take_of_length_le (Nat.le_of_eq (byteValues_length _))]
  · exact ⟨by simp, by simp, by simp [fromBytes]⟩

/-- `1 << bits`, on 64 bits. -/
theorem power_of_two_spec (bits : Std.U32) (small : bits.val < 64) :
    (1#u64 : Std.U64) <<< bits ⦃ power => power.val = 2 ^ bits.val ⦄ := by
  apply WP.spec_mono (U64.ShiftLeft_spec 1#u64 bits (by simpa using small))
  rintro power ⟨power_is, _⟩
  rw [power_is, Nat.shiftLeft_eq, show (1#u64 : Std.U64).val = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right (by omega) small)

/-- **`split_stateless_digest` cuts the digest where `slh_dsa_digest_message` of the BIP does.** -/
theorem split_stateless_digest_spec (digest : Array Std.U8 32#usize) :
    message_digest.split_stateless_digest digest ⦃ fields =>
      byteValues fields.fors_digest.val = slice (byteValues digest.val) 0 17 ∧
      fields.tree_index.val = fromBytes (slice (byteValues digest.val) 17 22) % 2 ^ 36 ∧
      fields.leaf_index.val = fromBytes (slice (byteValues digest.val) 22 24) % 2 ^ 9 ⦄ := by
  have height := tree_height
  have digest_length : (Array.to_slice digest).length = 32 := by simp [Array.to_slice]
  unfold message_digest.split_stateless_digest
  apply WP.spec_bind fors_digest_size_spec
  intro forsSize forsSize_is
  apply WP.spec_bind tree_index_size_spec
  intro treeSize treeSize_is
  apply WP.spec_bind (Usize.add_spec (x := forsSize) (y := treeSize) (by rw [forsSize_is, treeSize_is]; scalar_tac))
  intro leafOffset leafOffset_is
  obtain ⟨forsBytes, forsBytes_are, forsBytes_values⟩ := value_of_spec (read_prefix digest forsSize (by simp; omega))
  have forsBytes_length : forsBytes.length = 17 := by
    have : (byteValues forsBytes.val).length = 17 := by
      rw [forsBytes_values, List.length_take, TweakableHashes.byteValues_array_length, forsSize_is]; rfl
    rwa [byteValues_length] at this
  have copied := copy_same_length (Array.to_slice (Array.repeat 17#usize 0#u8)) forsBytes
    (by rw [forsBytes_length]; simp [Array.to_slice])
  obtain ⟨treeBytes, treeBytes_are, treeBytes_length, treeBytes_values⟩ := value_of_spec
    (read_range (Array.to_slice digest) forsSize leafOffset (by omega) (by omega))
  have treeBytes_of_the_array : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) digest { start := forsSize, «end» := leafOffset }
      = ok treeBytes := treeBytes_are
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair, forsBytes_are, copied, treeBytes_of_the_array]
  apply WP.spec_bind (big_endian_value_spec treeBytes (by omega))
  intro treeIndex treeIndex_is
  apply WP.spec_bind digest_prefix_size_spec
  intro prefixSize prefixSize_is
  obtain ⟨leafBytes, leafBytes_are, leafBytes_length, leafBytes_values⟩ := value_of_spec
    (read_range (Array.to_slice digest) leafOffset prefixSize (by omega) (by omega))
  have leafBytes_of_the_array : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) digest { start := leafOffset, «end» := prefixSize }
      = ok leafBytes := leafBytes_are
  simp only [leafBytes_of_the_array, bind_ok]
  apply WP.spec_bind (big_endian_value_spec leafBytes (by omega))
  intro leafIndex leafIndex_is
  apply WP.spec_bind tree_index_bits_spec
  intro treeBits treeBits_are
  apply WP.spec_bind (power_of_two_spec treeBits (by omega))
  intro treeCount treeCount_is
  rw [treeBits_are] at treeCount_is
  step as ⟨ tree, tree_is ⟩
  apply WP.spec_bind (power_of_two_spec params.SPHX_XMSS_HEIGHT (by omega))
  intro leafCount leafCount_is
  rw [height] at leafCount_is
  step as ⟨ leaf, leaf_is ⟩
  have leaf_small : leaf.val < 2 ^ 9 := by rw [leaf_is, leafCount_is]; exact Nat.mod_lt _ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.from_slice_val _ _ (by simpa using forsBytes_length), forsBytes_values, forsSize_is, slice, List.drop_zero]
  · rw [tree_is, treeCount_is, treeIndex_is, treeBytes_values, to_slice_values, slice, forsSize_is, leafOffset_is,
      forsSize_is, treeSize_is]
  · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show leaf.val < 2 ^ UScalarTy.U32.numBits from
      Nat.lt_of_lt_of_le leaf_small (by decide)), leaf_is, leafCount_is, leafIndex_is,
      leafBytes_values, to_slice_values, slice, leafOffset_is, prefixSize_is, forsSize_is, treeSize_is]

end ShrincsProofs.Rust.StatelessDigest
