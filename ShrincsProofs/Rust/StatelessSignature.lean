/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The decoding of a signature without state (`src/signature.rs`), as Aeneas translated it: 5,777 bytes and no other
length, cut where `slh_dsa_verify` of the BIP cuts them.
-/
import ShrincsProofs.Rust.Hypertree

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.Copies ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.Signature ShrincsProofs.Rust.StatelessDigest

namespace ShrincsProofs.Rust.StatelessSignature

open bitcoin2050_shrincs

/-! ## The sizes -/

theorem fors_signature_size_spec : params.FORS_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 2240 ⦄ := by
  have count := fors_count
  unfold params.FORS_SIGNATURE_SIZE_BYTES
  apply WP.spec_bind Fors.tree_signature_size_spec
  intro treeSize treeSize_is
  apply WP.spec_mono (Usize.mul_spec (x := params.SPHX_FORS_COUNT) (y := treeSize)
    (by rw [count, treeSize_is]; scalar_tac))
  intro size size_is
  rw [size_is, count, treeSize_is]

theorem hypertree_signature_size_spec : params.HYPERTREE_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 3520 ⦄ := by
  have layers := layer_count
  have wide : (UScalar.cast .Usize params.SPHX_LAYER_COUNT).val = 5 := by
    have small : 5 < 2 ^ UScalarTy.Usize.numBits := by simpa using (5#usize : Std.Usize).hBounds
    rw [UScalar.cast_val_eq, layers]
    exact Nat.mod_eq_of_lt small
  unfold params.HYPERTREE_SIGNATURE_SIZE_BYTES
  simp only [lift, bind_ok]
  apply WP.spec_bind Hypertree.layer_size_spec
  intro layerSize layerSize_is
  apply WP.spec_mono (Usize.mul_spec (x := UScalar.cast .Usize params.SPHX_LAYER_COUNT) (y := layerSize)
    (by rw [wide, layerSize_is]; scalar_tac))
  intro size size_is
  rw [size_is, wide, layerSize_is]

theorem slh_dsa_signature_size_spec : params.SPHX_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 5776 ⦄ := by
  have randomizer := randomizer_size
  unfold params.SPHX_SIGNATURE_SIZE_BYTES
  apply WP.spec_bind fors_signature_size_spec
  intro forsSize forsSize_is
  apply WP.spec_bind (Usize.add_spec (x := params.RANDOMIZER_SIZE_BYTES) (y := forsSize) (by scalar_tac))
  intro before before_is
  apply WP.spec_bind hypertree_signature_size_spec
  intro hypertreeSize hypertreeSize_is
  apply WP.spec_mono (Usize.add_spec (x := before) (y := hypertreeSize) (by scalar_tac))
  intro size size_is
  omega

theorem stateless_signature_size_spec : params.SHRINCS_SL_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 5777 ⦄ := by
  have indicator := indicator_size
  unfold params.SHRINCS_SL_SIGNATURE_SIZE_BYTES
  apply WP.spec_bind slh_dsa_signature_size_spec
  intro slhDsaSize slhDsaSize_is
  apply WP.spec_mono (Usize.add_spec (x := params.INDICATOR_SIZE_BYTES) (y := slhDsaSize) (by scalar_tac))
  intro size size_is
  omega

/-! ## The decoding -/

/-- The parts of a signature without state, where the BIP cuts them, the indicator byte counted. -/
def CutAsSlhDsa (bytes : List Nat) (view : signature.StatelessSignature) : Prop :=
  byteValues view.randomizer.val = slice bytes 1 17 ∧
    byteValues view.fors_trees.bytes.val = slice bytes 17 2257 ∧ view.fors_trees.bytes.length = 2240 ∧
    byteValues view.layers.val = slice bytes 2257 5777 ∧ view.layers.length = 3520

/-- The same bytes, counted after the indicator byte. -/
theorem slice_after_first (bytes : List Nat) (first last : Nat) :
    slice (bytes.drop 1) first last = slice bytes (1 + first) (1 + last) := by
  rw [slice, slice, List.drop_drop, Nat.add_sub_add_left]

/-- **`decode_stateless` refuses every length but 5,777 bytes, and cuts them where the BIP does.** -/
theorem decode_stateless_spec (signatureBytes : Slice Std.U8) :
    signature.decode_stateless signatureBytes ⦃ result =>
      match result with
      | core.result.Result.Ok (signature.SignatureView.Stateless view) =>
        signatureBytes.length = 5777 ∧ CutAsSlhDsa (byteValues signatureBytes.val) view
      | core.result.Result.Ok (signature.SignatureView.Stateful _) => False
      | core.result.Result.Err _ => signatureBytes.length ≠ 5777 ⦄ := by
  have indicator := indicator_size
  have randomizer_bytes := randomizer_size
  unfold signature.decode_stateless
  dsimp only
  apply WP.spec_bind stateless_signature_size_spec
  intro size size_is
  split
  · rename_i other_length
    simp only [WP.spec_ok]
    intro exact_length
    have : Slice.len signatureBytes = size := UScalar.eq_of_val_eq (by rw [Slice.len_val]; omega)
    simp [this] at other_length
  · rename_i right_length
    have length_is : signatureBytes.length = 5777 := by
      have : signatureBytes.length = size.val := by simpa using right_length
      omega
    apply WP.spec_bind (Usize.add_spec (x := params.INDICATOR_SIZE_BYTES) (y := params.RANDOMIZER_SIZE_BYTES)
      (by scalar_tac))
    intro forsOffset forsOffset_is
    apply WP.spec_bind fors_signature_size_spec
    intro forsSize forsSize_is
    apply WP.spec_bind (Usize.add_spec (x := forsOffset) (y := forsSize) (by scalar_tac))
    intro layersOffset layersOffset_is
    apply WP.spec_bind (read_range signatureBytes params.INDICATOR_SIZE_BYTES forsOffset (by omega) (by omega))
    rintro randomizerBytes ⟨randomizerBytes_length, randomizerBytes_are⟩
    obtain ⟨randomizer, randomizer_is, randomizer_value⟩ := array_of_slice 16#usize randomizerBytes
      (by rw [randomizerBytes_length]; simp; omega)
    simp only [randomizer_is, bind_ok]
    apply WP.spec_bind (read_range signatureBytes forsOffset layersOffset (by omega) (by omega))
    rintro forsBytes ⟨forsBytes_length, forsBytes_are⟩
    apply WP.spec_bind (read_range signatureBytes layersOffset size (by omega) (by omega))
    rintro layersBytes ⟨layersBytes_length, layersBytes_are⟩
    simp only [WP.spec_ok]
    have forsOffset_at : forsOffset.val = 17 := by omega
    have layersOffset_at : layersOffset.val = 2257 := by omega
    refine ⟨length_is, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [randomizer_value, randomizerBytes_are, indicator, forsOffset_at, slice]
    · dsimp only
      rw [forsBytes_are, forsOffset_at, layersOffset_at, slice]
    · dsimp only
      omega
    · dsimp only
      rw [layersBytes_are, layersOffset_at, size_is, slice]
    · dsimp only
      omega

end ShrincsProofs.Rust.StatelessSignature
