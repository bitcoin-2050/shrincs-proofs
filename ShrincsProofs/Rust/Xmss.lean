/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The climb of a tree of the hypertree (`src/trees.rs`), as Aeneas translated it: the loop of `xmss_pubkey_from_sig` of
the BIP, from the public key of a leaf to the root of the tree.
-/
import ShrincsProofs.Rust.Fxmss
import ShrincsProofs.Rust.StatelessDigest
import ShrincsProofs.Rust.WotsTw

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains ShrincsProofs.Rust.HashValues
open ShrincsProofs.Rust.StatelessAddresses ShrincsProofs.Rust.StatelessDigest
open ShrincsProofs.Rust.Tails ShrincsProofs.Rust.WholeTrees

namespace ShrincsProofs.Rust.Xmss

open bitcoin2050_shrincs

/-- The left child first: a node of an even index is the left one. -/
theorem ordered_children_spec (nodeIndex : Nat) (node sibling : Array Std.U8 16#usize) (side : trees.Side)
    (side_is : side = if nodeIndex % 2 = 0 then trees.Side.Left else trees.Side.Right) :
    trees.ordered_children node sibling side ⦃ children =>
      byteValues children.1.val ++ byteValues children.2.val
        = orderedChildren nodeIndex (byteValues node.val) (byteValues sibling.val) ⦄ := by
  unfold trees.ordered_children orderedChildren
  by_cases is_even : nodeIndex % 2 = 0
  · rw [ite_eq_left is_even] at side_is ⊢
    subst side_is
    simp only [WP.spec_ok]
  · rw [ite_eq_right is_even] at side_is ⊢
    subst side_is
    simp only [WP.spec_ok]

/-- A value of an array, as the list of the values reads it. -/
theorem value_read {COUNT : Std.Usize} (values : Array (Array Std.U8 16#usize) COUNT) (place : Std.Usize)
    (inside : place.val < COUNT.val) :
    ∃ value, Array.index_usize values place = ok value ∧
      byteValues value.val = valueOf (Array.to_slice values) place.val := by
  obtain ⟨value, value_is, read⟩ := element_read values place inside
  refine ⟨value, value_is, ?_⟩
  rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, show (Array.to_slice values).val = values.val by
    simp [Array.to_slice], read]
  rfl

/-- `levels` levels of the climb of `xmss_pubkey_from_sig`. -/
def xmssClimb (pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) (path leaf : List Nat) (levels : Nat) :
    List Nat :=
  (List.range levels).foldl (fun node level =>
    tweakableHash pkSeed (xmssTreeAddress layer treeAddress (level + 1) (keypairIndex / 2 ^ (level + 1)))
      (orderedChildren (keypairIndex / 2 ^ level) node (slice path (level * 16) ((level + 1) * 16)))) leaf

theorem xmssClimb_next (pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) (path leaf : List Nat)
    (level : Nat) :
    xmssClimb pkSeed layer treeAddress keypairIndex path leaf (level + 1)
      = tweakableHash pkSeed (xmssTreeAddress layer treeAddress (level + 1) (keypairIndex / 2 ^ (level + 1)))
          (orderedChildren (keypairIndex / 2 ^ level) (xmssClimb pkSeed layer treeAddress keypairIndex path leaf level)
            (slice path (level * 16) ((level + 1) * 16))) := by
  rw [xmssClimb, List.range_succ, List.foldl_concat]
  rfl

/-- **From the state of a seed, the whole climb of an engine is the climb of the BIP.** -/
theorem climbedNode_seeded (pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) (path leaf : List Nat)
    (siblings : Slice (Array Std.U8 16#usize)) (seed_length : pkSeed.length = 16) (leaf_length : leaf.length = 16)
    (levels : Nat) (enough : levels ≤ siblings.length)
    (low : levels < 65536) (path_is : ∀ level, level < levels → valueOf siblings level = slice path (level * 16) ((level + 1) * 16)) :
    climbedNode (seededState pkSeed) ((xmssTreeAddress layer treeAddress 0 0).take 16) keypairIndex siblings leaf levels
      = xmssClimb pkSeed layer treeAddress keypairIndex path leaf levels := by
  have node_length (level : Nat) : (xmssClimb pkSeed layer treeAddress keypairIndex path leaf level).length = 16 := by
    cases level with
    | zero => simpa [xmssClimb] using leaf_length
    | succ level => rw [xmssClimb_next, ChainOrder.tweakableHash_length]
  have address_is (height index : Nat) (low : height < 65536) : (xmssTreeAddress layer treeAddress 0 0).take 16
      ++ (bigEndian 2 height ++ bigEndian 4 index) = xmssTreeAddress layer treeAddress height index :=
    node_address _ _ _ _ _ _ low
  induction levels with
  | zero => simp only [climbedNode, xmssClimb, List.range_zero, List.foldl_nil]
  | succ level induction_hypothesis =>
    have reached := induction_hypothesis (by omega) (by omega) fun below inside => path_is below (by omega)
    have sibling_length := valueOf_length siblings level (by omega)
    have children_length : (orderedChildren (keypairIndex / 2 ^ level)
        (xmssClimb pkSeed layer treeAddress keypairIndex path leaf level) (valueOf siblings level)).length = 32 := by
      unfold orderedChildren
      split <;> simp [node_length, sibling_length]
    rw [climbedNode_next, reached, address_is _ _ (by omega), xmssClimb_next, tailHash_is_tweakableHash _ _ _ seed_length,
      path_is level (by omega)]
    rw [List.length_append, children_length]
    simp [xmssTreeAddress, packAddress, bigEndian_length]

/-- What the climb keeps true. -/
def Climbed (pkSeed : List Nat) (tree : address.AddressPrefix) (keypairIndex : Nat) (path leaf : List Nat)
    (current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U32) : Prop :=
  let (hashes, node, level) := current
  level.val ≤ 9 ∧ Seeded hashes pkSeed ∧
    byteValues node.val = xmssClimb pkSeed tree.height.val tree.index.val keypairIndex path leaf level.val

/-- **`xmss_root_from_leaf` climbs the tree as the BIP does**: nine levels. -/
theorem xmss_root_from_leaf_spec (hashes : tweakable.TweakableHash) (leaf : Array Std.U8 16#usize)
    (keypairIndex : Std.U32) (tree : address.AddressPrefix)
    (authenticationPath : Array (Array Std.U8 16#usize) 9#usize) (path pkSeed : List Nat)
    (seeded : Seeded hashes pkSeed)
    (path_is : ∀ level, level < 9 → valueOf (Array.to_slice authenticationPath) level
      = slice path (level * 16) ((level + 1) * 16)) :
    trees.xmss_root_from_leaf hashes leaf keypairIndex tree authenticationPath ⦃ result =>
      byteValues result.1.val = xmssClimb pkSeed tree.height.val tree.index.val keypairIndex.val path
        (byteValues leaf.val) 9 ∧
      Seeded result.2 pkSeed ⦄ := by
  have height := tree_height
  rcases KeySteps.xmss_steps hashes leaf keypairIndex tree authenticationPath
    with steps_are | ⟨root, after, given, ⟨same_state, _⟩, root_is⟩
  swap
  · rw [given, WP.spec_ok]
    refine ⟨?_, seeded.1, by rw [same_state]; exact seeded.2⟩
    rw [root_is, seeded.2]
    exact climbedNode_seeded pkSeed _ _ _ path _ _ seeded.1 (byteValues_array_length leaf) 9 (by simp [Array.to_slice])
      (by omega) path_is
  rw [steps_are]
  unfold trees.xmss_root_from_leaf_loop
  apply loop.spec_decr_nat (fun current => 9 - current.2.2.val)
    (Climbed pkSeed tree keypairIndex.val path (byteValues leaf.val))
  · rintro ⟨currentHashes, node, level⟩ climbed
    unfold Climbed at climbed
    dsimp only at climbed
    obtain ⟨level_low, current_seeded, node_is⟩ := climbed
    unfold trees.xmss_root_from_leaf_loop.body
    dsimp only
    split
    · rename_i below
      have inside : level.val < 9 := by
        have : level.val < params.SPHX_XMSS_HEIGHT.val := below
        omega
      have place_value := small_cast level (by omega)
      obtain ⟨sibling, sibling_read, sibling_is⟩ := value_read authenticationPath (UScalar.cast .Usize level)
        (by rw [place_value]; simpa using inside)
      rw [place_value, path_is level.val inside] at sibling_is
      simp only [lift, bind_ok, sibling_read]
      step as ⟨ parentHeight, parentHeight_is ⟩
      step as ⟨ parentIndex, parentIndex_is ⟩
      apply WP.spec_bind (xmss_tree_spec tree parentHeight parentIndex)
      intro parent parent_is
      step as ⟨ nodeIndex, nodeIndex_is ⟩
      have nodeIndex_value : (core.convert.num.FromU64U32.from nodeIndex).val = keypairIndex.val / 2 ^ level.val := by
        rw [← Nat.shiftRight_eq_div_pow, ← nodeIndex_is]
        simp
      apply WP.spec_bind (Fxmss.side_spec _)
      intro side side_is
      rw [nodeIndex_value] at side_is
      apply WP.spec_bind (ordered_children_spec _ node sibling side side_is)
      rintro ⟨left, right⟩ children_are
      simp only [uncurry_apply_pair]
      dsimp only at children_are
      apply WP.spec_bind (node_hash_spec currentHashes parent left right pkSeed current_seeded)
      rintro ⟨nextNode, nextHashes⟩ ⟨nextNode_is, next_seeded⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      dsimp only at nextNode_is next_seeded
      refine ⟨?_, by omega⟩
      unfold Climbed
      dsimp only
      refine ⟨by omega, next_seeded, ?_⟩
      rw [nextNode_is, children_are, parent_is, parentIndex_is, parentHeight_is, Nat.shiftRight_eq_div_pow,
        xmssClimb_next, node_is, sibling_is]
    · rename_i not_below
      have all : level.val = 9 := by
        have : ¬ level.val < params.SPHX_XMSS_HEIGHT.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [node_is, all]
      exact ⟨rfl, current_seeded⟩
  · unfold Climbed
    dsimp only
    exact ⟨by simp, seeded, by simp [xmssClimb]⟩

/-- The leaf, then the climb: `xmss_pubkey_from_sig` of the BIP. -/
theorem xmssPublicKey_is_a_climb (keypairIndex : Nat) (signature message pkSeed : List Nat) (layer treeAddress : Nat) :
    xmssPublicKeyFromSignature keypairIndex signature message pkSeed layer treeAddress
      = xmssClimb pkSeed layer treeAddress keypairIndex (slice signature 560 704)
          (wotsTwPublicKeyFromSignature (slice signature 0 560) message pkSeed layer treeAddress keypairIndex) 9 := rfl

end ShrincsProofs.Rust.Xmss
