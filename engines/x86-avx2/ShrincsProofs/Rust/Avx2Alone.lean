/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`T` of one list of values, which the AVX2 engine leaves to the portable code, and the count of its blocks. Functions of
`src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Sha256Stream
import ShrincsProofs.Rust.WholeKeys
import ShrincsProofs.Rust.Chains

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.WholeKeys ShrincsProofs.Rust.Sha256

namespace ShrincsProofs.Rust.Avx2Alone

open bitcoin2050_shrincs

theorem blocks_of_values_spec (count : Std.Usize) (few : count.val < 2 ^ 16) :
    avx2_tweakable.blocks_of_values count ⦃ blocks => blocks.val = (22 + 16 * count.val + 9 + 63) / 64 ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  have least : avx2_tweakable.MIN_PADDING_BYTES.val = 9 := by simp [avx2_tweakable.MIN_PADDING_BYTES]
  have block : params.SHA256_BLOCK_SIZE_BYTES = 64#usize := by simp [params.SHA256_BLOCK_SIZE_BYTES]
  unfold avx2_tweakable.blocks_of_values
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
    congr 1
    omega

/-- A stream that goes on after one block, from whatever hash value. -/
theorem resume_from_spec (state : Array Std.U32 8#usize) (count : Std.U64) (one_block : count.val = 64) :
    sha256_stream.Sha256Stream.resume state count ⦃ stream =>
      Sha256Stream.AbsorbedFrom (hashWordsOf state) 64 stream [] ⦄ := by
  unfold sha256_stream.Sha256Stream.resume
  simp only [WP.spec_ok]
  refine ⟨rfl, rfl, by simp, ?_⟩
  dsimp only
  rw [one_block]
  rfl

theorem compress_values_alone_spec (state : Array Std.U32 8#usize) (hashAddress : address.Address)
    (values : Slice (Array Std.U8 16#usize)) (few : values.length < 2 ^ 20) :
    avx2_tweakable.compress_values_alone state hashAddress values ⦃ output => byteValues output.val
      = messageHash (hashWordsOf state) (addressValues hashAddress ++ values.val.flatMap fun value =>
        byteValues value.val) ⦄ := by
  have tweak_length := addressValues_length hashAddress
  have flat_length (list : List (Array Std.U8 16#usize)) :
      (list.flatMap fun value => byteValues value.val).length = 16 * list.length := by
    induction list with
    | nil => rfl
    | cons value others induction_hypothesis =>
      rw [List.flatMap_cons, List.length_append, induction_hypothesis, byteValues_length, List.length_cons]
      simp
      omega
  obtain ⟨flat, flat_is, flat_values⟩ : ∃ flat, core.slice.SliceArray.as_flattened values = ok flat ∧
      byteValues flat.val = values.val.flatMap fun value => byteValues value.val := by
    have same_bytes : byteValues (values.val.flatMap fun value => value.val)
        = values.val.flatMap fun value => byteValues value.val := by
      simp only [byteValues, List.map_flatMap]
    have fits : (values.val.flatMap fun value => value.val).length ≤ Usize.max := by
      have length := congrArg List.length same_bytes
      rw [flat_length, byteValues_length] at length
      have same_few : values.val.length < 2 ^ 20 := few
      have room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      omega
    refine ⟨.from _ fits, ?_, by rw [Slice.from_val]; exact same_bytes⟩
    unfold core.slice.SliceArray.as_flattened
    exact dif_pos fits
  unfold avx2_tweakable.compress_values_alone address.Address.as_bytes engine.Sha256Engine.portable
    engine.HashEngine.new
  simp only [lift, bind_ok, flat_is]
  apply WP.spec_bind (resume_from_spec state _ (by simp [params.SHA256_BLOCK_SIZE_BYTES]))
  intro resumed resumed_is
  apply WP.spec_bind (Sha256Stream.update_from_spec _ 64 resumed _ _ _ resumed_is)
  rintro ⟨with_tweak, hashing1⟩ with_tweak_is
  simp only [uncurry_apply_pair]
  dsimp only at with_tweak_is
  rw [to_slice_values, List.nil_append] at with_tweak_is
  apply WP.spec_bind (Sha256Stream.update_from_spec _ 64 with_tweak hashing1 flat _ with_tweak_is)
  rintro ⟨with_input, hashing2⟩ with_input_is
  simp only [uncurry_apply_pair]
  dsimp only at with_input_is
  rw [flat_values] at with_input_is
  have whole_length : (addressValues hashAddress ++ values.val.flatMap fun value => byteValues value.val).length
      = 22 + 16 * values.length := by
    rw [List.length_append, flat_length]
    change (addressValues hashAddress).length + _ = _
    rw [tweak_length]
  apply WP.spec_bind (Sha256Stream.finalize_from_spec _ 64 rfl with_input hashing2 _ with_input_is
    (by change 64 + (addressValues hashAddress ++ _).length < _; rw [whole_length]; omega))
  rintro ⟨digest, hashing3⟩ digest_is
  simp only [uncurry_apply_pair]
  dsimp only at digest_is
  apply WP.spec_mono (truncate_digest_spec digest)
  intro output output_is
  rw [output_is, digest_is, messageHash, paddingAfter]
  change (digestBytes (hashBlocks _ ((addressValues hashAddress ++ _) ++ _))).take 16 = _
  have same (length : Nat) : (64 + length) % 64 = length % 64 := by omega
  rw [same]
  rfl

end ShrincsProofs.Rust.Avx2Alone
