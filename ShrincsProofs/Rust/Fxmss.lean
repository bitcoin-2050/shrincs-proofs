/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The climb of the FXMSS tree (`src/trees.rs`), as Aeneas translated it: `fxmss_pubkey_from_sig` of the BIP, from
the public key of a leaf to the root of the tree.
-/
import ShrincsProofs.Rust.HashValues

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.HashValues

namespace ShrincsProofs.Rust.Fxmss

open bitcoin2050_shrincs

/-- A node is a left child when its index is even. -/
theorem side_spec (nodeIndex : Std.U64) :
    trees.Side.of_index nodeIndex ⦃ side =>
      side = if nodeIndex.val % 2 = 0 then trees.Side.Left else trees.Side.Right ⦄ := by
  unfold trees.Side.of_index
  by_cases even_index : nodeIndex.val % 2 = 0
  · have answer : core.num.U64.is_multiple_of nodeIndex 2#u64 = ok true := by
      simp [core.num.U64.is_multiple_of, UScalar.is_multiple_of, even_index]
    simp [answer, even_index]
  · have answer : core.num.U64.is_multiple_of nodeIndex 2#u64 = ok false := by
      simp [core.num.U64.is_multiple_of, UScalar.is_multiple_of, even_index]
    simp [answer, even_index]

theorem saturating_add_value (first second : Std.U8) :
    (core.num.U8.saturating_add first second).val = min 255 (first.val + second.val) := by
  have small : min 255 (first.val + second.val) < 2 ^ 8 := by omega
  have largest : UScalar.max UScalarTy.U8 = 255 := by simp [U8.max, U8.numBits]
  simp only [core.num.U8.saturating_add, UScalar.saturating_add, UScalar.val, largest]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt small

/-- What the climb keeps true. -/
def Climbed (pkSeed : List Nat) (leaf : trees.FxmssLeaf) (path : Slice Std.U8)
    (leafPublicKey : List Nat) (levels : Nat)
    (current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U64 × Std.U8 × Std.Usize) : Prop :=
  let (hashes, node, ancestorIndex, parentHeight, level) := current
  level.val ≤ levels ∧ Seeded hashes pkSeed ∧ ancestorIndex.val = leaf.index.val / 2 ^ level.val ∧
    parentHeight.val = leaf.height.val + level.val ∧
    byteValues node.val
      = fxmssClimb pkSeed leaf.height.val leaf.index.val (byteValues path.val) leafPublicKey level.val

/-- **`fxmss_root_from_leaf` climbs the tree as the BIP does**, one level for each node of the path. -/
theorem fxmss_root_from_leaf_spec (hashes : tweakable.TweakableHash) (leafPublicKey : Array Std.U8 16#usize)
    (leaf : trees.FxmssLeaf) (path : Slice Std.U8) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed)
    (levels : Nat) (path_length : path.length = 16 * levels) (fits : leaf.height.val + levels ≤ 255) :
    trees.fxmss_root_from_leaf hashes leafPublicKey leaf path ⦃ result =>
      byteValues result.1.val = fxmssClimb pkSeed leaf.height.val leaf.index.val (byteValues path.val)
        (byteValues leafPublicKey.val) levels ∧
      Seeded result.2 pkSeed ⦄ := by
  have hash_bytes := hash_size
  unfold trees.fxmss_root_from_leaf trees.fxmss_root_from_leaf_loop
  dsimp only
  step as ⟨ nodeCount, nodeCount_is ⟩
  have count_value : nodeCount.val = levels := by
    rw [nodeCount_is, hash_bytes, Slice.len_val, path_length]
    exact Nat.mul_div_cancel_left levels (by omega)
  simp only [lift, bind_ok]
  apply loop.spec_decr_nat (fun current => levels - current.2.2.2.2.val)
    (Climbed pkSeed leaf path (byteValues leafPublicKey.val) levels)
  · rintro ⟨currentHashes, node, ancestorIndex, parentHeight, level⟩ climbed
    unfold Climbed at climbed
    dsimp only at climbed
    obtain ⟨level_low, current_seeded, ancestor_is, height_is, node_is⟩ := climbed
    unfold trees.fxmss_root_from_leaf_loop.body
    dsimp only
    split
    · rename_i below
      have inside : level.val < levels := by
        have : level.val < nodeCount.val := below
        omega
      step as ⟨ firstByte, firstByte_is ⟩
      have first_at : firstByte.val = level.val * 16 := by rw [firstByte_is, hash_bytes, Nat.mul_comm]
      apply WP.spec_bind (hash_value_at_spec path firstByte (by omega))
      intro sibling sibling_value
      rw [first_at] at sibling_value
      have nextHeight_is : (core.num.U8.saturating_add parentHeight 1#u8).val = parentHeight.val + 1 := by
        rw [saturating_add_value]
        have : (1#u8 : Std.U8).val = 1 := rfl
        omega
      simp only [lift, bind_ok]
      set nextHeight := core.num.U8.saturating_add parentHeight 1#u8
      step as ⟨ parentIndex, parentIndex_is ⟩
      apply WP.spec_bind (fxmss_tree_spec _)
      intro parent parent_is
      dsimp only at parent_is
      apply WP.spec_bind (side_spec ancestorIndex)
      intro side side_is
      have parent_index : parentIndex.val = ancestorIndex.val / 2 := by
        rw [parentIndex_is, Nat.shiftRight_eq_div_pow]
      have next_index : parentIndex.val = leaf.index.val / 2 ^ (level.val + 1) := by
        rw [parent_index, ancestor_is, Nat.div_div_eq_div_mul, Nat.pow_succ]
      -- The node one level up, whatever the side of this one.
      apply WP.spec_bind (Pₘ := fun children : Array Std.U8 16#usize × Array Std.U8 16#usize =>
        tweakableHash pkSeed (addressValues parent) (byteValues children.1.val ++ byteValues children.2.val)
          = fxmssClimb pkSeed leaf.height.val leaf.index.val (byteValues path.val) (byteValues leafPublicKey.val)
              (level.val + 1))
      · unfold trees.ordered_children
        have one_more : fxmssClimb pkSeed leaf.height.val leaf.index.val (byteValues path.val)
            (byteValues leafPublicKey.val) (level.val + 1)
            = fxmssParent pkSeed leaf.height.val leaf.index.val level.val (byteValues node.val) (byteValues sibling.val) := by
          rw [fxmssClimb, List.range_succ, List.foldl_concat, show (level.val + 1) * 16 = level.val * 16 + 16 by ring, ← sibling_value, node_is]
          rfl
        have parent_value : addressValues parent
            = fxmssTreeAddress (leaf.height.val + level.val + 1) (leaf.index.val / 2 ^ level.val / 2) := by
          rw [parent_is, parent_index, ancestor_is, nextHeight_is, height_is]
        rw [one_more, fxmssParent, parent_value, side_is, ancestor_is]
        split
        · rename_i even
          split at even
          · rename_i is_even
            simp only [WP.spec_ok, is_even, ↓reduceIte]
          · cases even
        · rename_i odd
          split at odd
          · cases odd
          · rename_i is_odd
            simp only [WP.spec_ok, is_odd, ↓reduceIte]
      · rintro ⟨left, right⟩ next_node
        simp only [uncurry_apply_pair]
        dsimp only at next_node
        apply WP.spec_bind (node_hash_spec currentHashes parent left right pkSeed current_seeded)
        rintro ⟨nextNode, nextHashes⟩ ⟨nextNode_is, next_seeded⟩
        simp only [uncurry_apply_pair]
        dsimp only at nextNode_is next_seeded
        step as ⟨ nextLevel, nextLevel_is ⟩
        refine ⟨?_, by omega⟩
        unfold Climbed
        dsimp only
        rw [nextLevel_is]
        exact ⟨by omega, next_seeded, next_index, by omega, by rw [nextNode_is, next_node]⟩
    · rename_i not_below
      have all : level.val = levels := by
        have : ¬ level.val < nodeCount.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [node_is, all]
      exact ⟨rfl, current_seeded⟩
  · unfold Climbed
    dsimp only
    refine ⟨by simp, seeded, by simp, by simp, ?_⟩
    simp [fxmssClimb]

end ShrincsProofs.Rust.Fxmss
