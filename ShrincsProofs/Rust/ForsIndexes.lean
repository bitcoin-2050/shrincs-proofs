/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The leaves that a FORS signature reveals (`fors_leaf_indexes` of `src/trees.rs`), as Aeneas translated it.
-/
import ShrincsProofs.Rust.Base2b
import ShrincsProofs.Rust.Chains
import ShrincsProofs.Rust.StatelessAddresses

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains ShrincsProofs.Rust.StatelessAddresses

open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.StatelessDigest

theorem fors_height : params.SPHX_FORS_HEIGHT.val = 13 := by simp [params.SPHX_FORS_HEIGHT]
theorem fors_count : params.SPHX_FORS_COUNT.val = 10 := by simp [params.SPHX_FORS_COUNT]

/-- A 32-bit number read as an index of memory. -/
theorem small_cast (value : Std.U32) (small : value.val < 2 ^ 16) : (UScalar.cast .Usize value).val = value.val := by
  have wide : 65535 < 2 ^ UScalarTy.Usize.numBits := by simpa using (65535#usize : Std.Usize).hBounds
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

end ShrincsProofs.Rust.StatelessDigest

namespace ShrincsProofs.Rust.Fors

open ShrincsProofs.Rust.StatelessDigest

/-! ## The leaves that the digest chooses -/

/-- The index of the leaf revealed in a tree. -/
def leafIndexOf (indexes : Array Std.U32 10#usize) (tree : Nat) : Nat := (indexes.val.map (·.val)).getD tree 0

theorem leafIndex_read (indexes : Array Std.U32 10#usize) (tree : Std.Usize) (inside : tree.val < 10) :
    ∃ index, Array.index_usize indexes tree = ok index ∧ index.val = leafIndexOf indexes tree.val := by
  obtain ⟨index, index_is, read⟩ := element_read indexes tree (by simpa using inside)
  refine ⟨index, index_is, ?_⟩
  rw [leafIndexOf, List.getD_eq_getElem?_getD, List.getElem?_map, read]
  rfl

theorem leafIndex_written (indexes : Array Std.U32 10#usize) (tree : Std.Usize) (index : Std.U32) (other : Nat)
    (inside : tree.val < 10) :
    leafIndexOf (indexes.set tree index) other = if tree.val = other then index.val else leafIndexOf indexes other := by
  have inside_list : tree.val < (indexes.val.map (·.val)).length := by simpa using inside
  rw [leafIndexOf, Array.set_val_eq, List.map_set, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases here : tree.val = other
  · rw [ite_eq_left here, ite_eq_left here, ite_eq_left inside_list]
    rfl
  · rw [ite_eq_right here, ite_eq_right here, ← List.getD_eq_getElem?_getD]
    rfl

/-- **`fors_leaf_indexes` counts the leaves across the forest**: `i * 2**13 + base_2b(digest, 13, 10)[i]`. -/
theorem fors_leaf_indexes_spec (messageDigest : Array Std.U8 17#usize) :
    trees.fors_leaf_indexes messageDigest ⦃ indexes =>
      ∀ tree, tree < 10 → leafIndexOf indexes tree
        = tree * 2 ^ 13 + (base2b (byteValues messageDigest.val) 13 10).getD tree 0 ⦄ := by
  have height := fors_height
  have count := fors_count
  unfold trees.fors_leaf_indexes
  simp only [lift, bind_ok]
  apply WP.spec_bind (Base2b.base_2b_spec 10#usize (Array.to_slice messageDigest) params.SPHX_FORS_HEIGHT (by omega)
    (by omega) (by simp; scalar_tac))
  intro inTree inTree_is
  change inTree.val.map (·.val) = base2b (byteValues (Array.to_slice messageDigest).val) params.SPHX_FORS_HEIGHT.val 10
    at inTree_is
  rw [to_slice_values, height] at inTree_is
  set chosen := base2b (byteValues messageDigest.val) 13 10 with chosen_are
  unfold trees.fors_leaf_indexes_loop
  apply loop.spec_decr_nat (fun current => 10 - current.2.val)
    (fun current => current.2.val ≤ 10 ∧ ∀ tree, tree < current.2.val → leafIndexOf current.1 tree
      = tree * 2 ^ 13 + chosen.getD tree 0)
  · rintro ⟨current, tree⟩ ⟨tree_low, written⟩
    unfold trees.fors_leaf_indexes_loop.body
    dsimp only at tree_low written ⊢
    split
    · rename_i below
      have inside : tree.val < 10 := by
        have : tree.val < params.SPHX_FORS_COUNT.val := below
        omega
      have wide : (UScalar.cast .U32 tree).val = tree.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_trans inside (by decide))
      obtain ⟨index, index_is, index_read⟩ := element_read inTree tree (by simpa using inside)
      have index_value : index.val = chosen.getD tree.val 0 := by
        rw [← inTree_is, List.getD_eq_getElem?_getD, List.getElem?_map, index_read]
        rfl
      have index_small : index.val < 2 ^ 13 := by
        have there : chosen[tree.val]? = some index.val := by rw [← inTree_is, List.getElem?_map, index_read]; rfl
        exact base2b_lt _ _ _ _ (List.mem_of_getElem? there)
      simp only [lift, bind_ok, index_is]
      apply WP.spec_bind (U32.ShiftLeft_spec (UScalar.cast .U32 tree) params.SPHX_FORS_HEIGHT (by rw [height]; simp))
      rintro first ⟨first_is, _⟩
      have first_value : first.val = tree.val * 2 ^ 13 := by
        rw [first_is, wide, height, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      have same_index : (core.convert.num.FromU32U16.from index).val = index.val := by simp
      step as ⟨ leaf, leaf_is ⟩
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Array.update_spec current tree leaf
        (by simpa using inside))
      simp only [updated_is, bind_ok]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, fun other other_below => ?_, by omega⟩
      rw [updated_value, leafIndex_written _ _ _ _ inside]
      by_cases here : tree.val = other
      · rw [ite_eq_left here, ← here, leaf_is, first_value, same_index, index_value]
      · rw [ite_eq_right here]
        exact written other (by omega)
    · rename_i not_below
      have all : tree.val = 10 := by
        have : ¬ tree.val < params.SPHX_FORS_COUNT.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [← all]
      exact written
  · exact ⟨by simp, fun tree below => absurd below (by simp)⟩

end ShrincsProofs.Rust.Fors
