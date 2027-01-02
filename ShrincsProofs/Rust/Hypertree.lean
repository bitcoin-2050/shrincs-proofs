/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The five layers of the hypertree (`src/verify.rs`), as Aeneas translated them: the loop of `hypertree_verify` of the
BIP, where the root of each tree is the message that the tree above signs.
-/
import ShrincsProofs.Rust.Fors

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains ShrincsProofs.Rust.HashValues
open ShrincsProofs.Rust.StatelessDigest

namespace ShrincsProofs.Rust.Hypertree

open bitcoin2050_shrincs

/-! ## The sizes of a layer -/

theorem chains_size_spec : params.WOTS_TW_CHAINS_SIZE_BYTES ⦃ size => size.val = 560 ⦄ := by
  have chain_count : params.WOTS_TW_CHAIN_COUNT.val = 35 := by simp [params.WOTS_TW_CHAIN_COUNT]
  have hash_bytes := hash_size
  unfold params.WOTS_TW_CHAINS_SIZE_BYTES
  apply WP.spec_mono (Usize.mul_spec (by rw [chain_count, hash_bytes]; scalar_tac))
  intro size size_is
  rw [size_is, chain_count, hash_bytes]

theorem layer_size_spec : params.SPHX_XMSS_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 704 ⦄ := by
  have hash_bytes := hash_size
  have height := tree_height
  have levels := small_cast params.SPHX_XMSS_HEIGHT (by omega)
  unfold params.SPHX_XMSS_SIGNATURE_SIZE_BYTES
  simp only [lift, bind_ok]
  apply WP.spec_bind (Usize.mul_spec (x := params.HASH_SIZE_BYTES) (y := UScalar.cast .Usize params.SPHX_XMSS_HEIGHT)
    (by rw [hash_bytes, levels, height]; scalar_tac))
  intro path path_is
  rw [hash_bytes, levels, height] at path_is
  apply WP.spec_bind chains_size_spec
  intro chains chains_are
  apply WP.spec_mono (Usize.add_spec (x := chains) (y := path) (by scalar_tac))
  intro size size_is
  omega

/-! ## From one layer to the next -/

/-- The index of the leaf in the tree above. -/
theorem low_bits_spec (treeIndex : Std.U64) :
    verify.low_bits_of_tree_index treeIndex ⦃ leaf => leaf.val = treeIndex.val % 2 ^ 9 ⦄ := by
  have height := tree_height
  unfold verify.low_bits_of_tree_index
  apply WP.spec_bind (power_of_two_spec params.SPHX_XMSS_HEIGHT (by omega))
  intro leafCount leafCount_is
  rw [height] at leafCount_is
  step as ⟨ lowBits, lowBits_are ⟩
  have small : lowBits.val < 2 ^ 9 := by rw [lowBits_are, leafCount_is]; exact Nat.mod_lt _ (by norm_num)
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show lowBits.val < 2 ^ UScalarTy.U32.numBits from
    Nat.lt_of_lt_of_le small (by decide)), lowBits_are, leafCount_is]

/-- **One turn of the loop is one layer of the BIP**: the root of its tree, and the place of this root in the tree
above. -/
theorem layer_spec (hashes : tweakable.TweakableHash) (layers : Slice Std.U8) (message : Array Std.U8 16#usize)
    (treeIndex : Std.U64) (leafIndex : Std.U32) (layer : Std.U8) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed)
    (layers_length : layers.length = 3520) (inside : layer.val < 5) :
    verify.hypertree_root_loop.body layers hashes message treeIndex leafIndex layer ⦃ next =>
      ∃ following, next = ControlFlow.cont following ∧ Seeded following.1 pkSeed ∧
        byteValues following.2.1.val = xmssPublicKeyFromSignature leafIndex.val
          (slice (byteValues layers.val) (layer.val * 704) ((layer.val + 1) * 704)) (byteValues message.val) pkSeed
          layer.val treeIndex.val ∧
        following.2.2.1.val = treeIndex.val / 2 ^ 9 ∧ following.2.2.2.1.val = treeIndex.val % 2 ^ 9 ∧
        following.2.2.2.2.val = layer.val + 1 ⦄ := by
  have height := tree_height
  have below : layer < params.SPHX_LAYER_COUNT := by
    have := layer_count
    change layer.val < params.SPHX_LAYER_COUNT.val
    omega
  unfold verify.hypertree_root_loop.body
  rw [ite_eq_left below]
  have wide : (core.convert.num.FromUsizeU8.from layer).val = layer.val := by simp
  simp only [lift, bind_ok]
  apply WP.spec_bind layer_size_spec
  intro layerSize layerSize_is
  apply WP.spec_bind (Usize.mul_spec (x := layerSize) (y := core.convert.num.FromUsizeU8.from layer)
    (by rw [layerSize_is, wide]; scalar_tac))
  intro firstByte firstByte_is
  rw [layerSize_is, wide] at firstByte_is
  apply WP.spec_bind chains_size_spec
  intro chainsSize chainsSize_is
  apply WP.spec_bind (Usize.add_spec (x := firstByte) (y := chainsSize) (by scalar_tac))
  intro pathOffset pathOffset_is
  apply WP.spec_bind (read_range layers firstByte pathOffset (by omega) (by omega))
  rintro chainBytes ⟨chainBytes_length, chainBytes_are⟩
  apply WP.spec_bind (hash_values_spec 35#usize chainBytes (by
    have : (35#usize : Std.Usize).val = 35 := rfl
    omega))
  intro chainValues chainValues_are
  apply WP.spec_bind (Usize.add_spec (x := firstByte) (y := layerSize) (by scalar_tac))
  intro layerEnd layerEnd_is
  apply WP.spec_bind (read_range layers pathOffset layerEnd (by omega) (by omega))
  rintro pathBytes ⟨pathBytes_length, pathBytes_are⟩
  apply WP.spec_bind (hash_values_spec 9#usize pathBytes (by
    have : (9#usize : Std.Usize).val = 9 := rfl
    omega))
  intro path path_is
  -- The bytes of the layer, where the BIP cuts them.
  have first_at : firstByte.val = layer.val * 704 + 0 := by omega
  have path_at : pathOffset.val = layer.val * 704 + 560 := by omega
  have end_at : layerEnd.val = layer.val * 704 + 704 := by omega
  set layerSignature := slice (byteValues layers.val) (layer.val * 704) ((layer.val + 1) * 704) with layerSignature_is
  have chainBytes_value : byteValues chainBytes.val = slice layerSignature 0 560 := by
    rw [chainBytes_are, layerSignature_is, Fors.slice_of_slice _ _ _ _ _ (by omega), slice, first_at, path_at]
  have pathBytes_value : byteValues pathBytes.val = slice layerSignature 560 704 := by
    rw [pathBytes_are, layerSignature_is, Fors.slice_of_slice _ _ _ _ _ (by omega), slice, path_at, end_at]
  rw [chainBytes_value] at chainValues_are
  rw [pathBytes_value] at path_is
  apply WP.spec_bind (WotsTw.wots_tw_public_key_from_signature_spec hashes chainValues message _
    (slice layerSignature 0 560) pkSeed seeded (fun chain chain_inside =>
      chainValues_are chain (by simpa using chain_inside)))
  rintro ⟨leafKey, hashes1⟩ ⟨leafKey_is, seeded1⟩
  simp only [uncurry_apply_pair]
  dsimp only at leafKey_is seeded1
  apply WP.spec_bind (Xmss.xmss_root_from_leaf_spec hashes1 leafKey leafIndex _ path
    (slice layerSignature 560 704) pkSeed seeded1 (fun level level_inside =>
      path_is level (by simpa using level_inside)))
  rintro ⟨treeRoot, hashes2⟩ ⟨treeRoot_is, seeded2⟩
  simp only [uncurry_apply_pair]
  dsimp only at treeRoot_is seeded2
  rw [leafKey_is, ← Xmss.xmssPublicKey_is_a_climb] at treeRoot_is
  apply WP.spec_bind (low_bits_spec treeIndex)
  intro nextLeaf nextLeaf_is
  step as ⟨ nextTree, nextTree_is ⟩
  have nextTree_value : nextTree.val = treeIndex.val / 2 ^ 9 := by
    rw [nextTree_is, height, Nat.shiftRight_eq_div_pow]
  step as ⟨ nextLayer, nextLayer_is ⟩
  exact ⟨_, rfl, seeded2, treeRoot_is, nextTree_value, nextLeaf_is, nextLayer_is⟩

/-- What each layer keeps true: the layers left to climb lead to the same root. -/
def SameRoot (signature pkSeed root : List Nat)
    (current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U64 × Std.U32 × Std.U8) : Prop :=
  let (hashes, message, treeIndex, leafIndex, layer) := current
  layer.val ≤ 5 ∧ Seeded hashes pkSeed ∧
    hypertreeRoot signature pkSeed (5 - layer.val) layer.val (byteValues message.val) treeIndex.val leafIndex.val = root

/-- **`hypertree_root` is the loop of `hypertree_verify` of the BIP.** -/
theorem hypertree_root_spec (hashes : tweakable.TweakableHash) (layers : Slice Std.U8)
    (forsPublicKey : Array Std.U8 16#usize) (treeIndex : Std.U64) (leafIndex : Std.U32) (pkSeed : List Nat)
    (seeded : Seeded hashes pkSeed) (layers_length : layers.length = 3520) :
    verify.hypertree_root hashes layers forsPublicKey treeIndex leafIndex ⦃ result =>
      byteValues result.1.val = hypertreeRoot (byteValues layers.val) pkSeed 5 0 (byteValues forsPublicKey.val)
        treeIndex.val leafIndex.val ∧
      Seeded result.2 pkSeed ⦄ := by
  have layer_total := layer_count
  unfold verify.hypertree_root verify.hypertree_root_loop
  apply loop.spec_decr_nat (fun current => 5 - current.2.2.2.2.val)
    (SameRoot (byteValues layers.val) pkSeed
      (hypertreeRoot (byteValues layers.val) pkSeed 5 0 (byteValues forsPublicKey.val) treeIndex.val leafIndex.val))
  · rintro ⟨currentHashes, message, currentTree, currentLeaf, layer⟩ same_root
    unfold SameRoot at same_root
    dsimp only at same_root
    obtain ⟨layer_low, current_seeded, root_is⟩ := same_root
    by_cases inside : layer.val < 5
    · apply WP.spec_mono (layer_spec currentHashes layers message currentTree currentLeaf layer pkSeed current_seeded
        layers_length inside)
      rintro _ ⟨⟨nextHashes, treeRoot, nextTree, nextLeaf, nextLayer⟩, rfl, next_seeded, treeRoot_is, nextTree_is,
        nextLeaf_is, nextLayer_is⟩
      dsimp only at next_seeded treeRoot_is nextTree_is nextLeaf_is nextLayer_is ⊢
      refine ⟨?_, by omega⟩
      unfold SameRoot
      dsimp only
      refine ⟨by omega, next_seeded, ?_⟩
      rw [← root_is, show 5 - layer.val = (5 - nextLayer.val) + 1 by omega, treeRoot_is, nextLeaf_is, nextTree_is,
        nextLayer_is]
      rfl
    · have all : layer.val = 5 := by omega
      have not_below : ¬ layer < params.SPHX_LAYER_COUNT := by
        change ¬ layer.val < params.SPHX_LAYER_COUNT.val
        omega
      unfold verify.hypertree_root_loop.body
      dsimp only
      rw [ite_eq_right not_below]
      simp only [WP.spec_ok]
      rw [all] at root_is
      exact ⟨root_is, current_seeded⟩
  · unfold SameRoot
    dsimp only
    exact ⟨by simp, seeded, rfl⟩

end ShrincsProofs.Rust.Hypertree
