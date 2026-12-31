/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key that a FORS signature gives (`src/trees.rs`), as Aeneas translated it: `fors_pubkey_from_sig` of the
BIP, which is Algorithm 17 of FIPS 205. The crate climbs the ten trees together, one level at a time; the BIP climbs
them one after the other.
-/
import ShrincsProofs.Rust.Xmss

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains ShrincsProofs.Rust.HashValues
open ShrincsProofs.Rust.StatelessAddresses ShrincsProofs.Rust.StatelessDigest

namespace ShrincsProofs.Rust.Fors

open bitcoin2050_shrincs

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

/-! ## One block for each tree -/

/-- The first `count` trees have their block: an address, an input, the padding. -/
def Filled (blocks : Array (Array Std.U8 64#usize) 10#usize) (addressOf inputOf : Nat → List Nat) (count : Nat) : Prop :=
  ∀ tree, tree < count → (blocks.val[tree]?).map (fun block : Array Std.U8 64#usize => byteValues block.val)
    = some (paddedTail (addressOf tree ++ inputOf tree))

theorem one_more_filled (blocks : Array (Array Std.U8 64#usize) 10#usize) (addressOf inputOf : Nat → List Nat)
    (tree : Std.Usize) (block : Array Std.U8 64#usize) (filled : Filled blocks addressOf inputOf tree.val)
    (inside : tree.val < 10)
    (block_is : byteValues block.val = paddedTail (addressOf tree.val ++ inputOf tree.val)) :
    ∃ next, Array.update blocks tree block = ok next ∧ Filled next addressOf inputOf (tree.val + 1) := by
  obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Array.update_spec blocks tree block
    (by simpa using inside))
  refine ⟨updated, updated_is, fun other below => ?_⟩
  have inside_list : tree.val < blocks.val.length := by simpa using inside
  rw [updated_value, Array.set_val_eq, List.getElem?_set]
  by_cases here : tree.val = other
  · subst here
    rw [ite_eq_left rfl, ite_eq_left inside_list, Option.map_some, block_is]
  · rw [ite_eq_right here]
    exact filled other (by omega)

/-- One more block after the seed is a tweakable hash of the BIP. -/
theorem blockHash_is_tweakableHash (pkSeed address input : List Nat) (seed_length : pkSeed.length = 16)
    (short : (address ++ input).length ≤ 55) :
    blockHash pkSeed (paddedTail (address ++ input)) = tweakableHash pkSeed address input := by
  rw [blockHash_of_tail _ _ seed_length short, tweakableHash, List.append_assoc (pkSeed ++ zeros 48)]

/-- The hashes of the ten trees, side by side. -/
theorem hash_of_each_tree (hashes : tweakable.TweakableHash) (blocks : Array (Array Std.U8 64#usize) 10#usize)
    (nodes : Array (Array Std.U8 16#usize) 10#usize) (addressOf inputOf : Nat → List Nat) (pkSeed : List Nat)
    (seeded : Seeded hashes pkSeed) (filled : Filled blocks addressOf inputOf 10)
    (short : ∀ tree, tree < 10 → (addressOf tree ++ inputOf tree).length ≤ 55) :
    tweakable.TweakableHash.hash_blocks hashes (Array.to_slice blocks) (Array.to_slice nodes) ⦃ result =>
      Seeded result.1 pkSeed ∧ result.2.length = 10 ∧
      ∀ tree, tree < 10 → valueOf result.2 tree = tweakableHash pkSeed (addressOf tree) (inputOf tree) ⦄ := by
  have ten_blocks : (Array.to_slice blocks).length = 10 := by simp [Array.to_slice]
  apply WP.spec_mono (hash_blocks_spec hashes _ _ pkSeed seeded (by simp [Array.to_slice]))
  rintro ⟨after, outputs⟩ ⟨seeded_after, outputs_length, outputs_are⟩
  dsimp only at seeded_after outputs_length outputs_are ⊢
  refine ⟨seeded_after, by rw [outputs_length, ten_blocks], fun tree inside => ?_⟩
  have output_is := outputs_are tree (by omega)
  have block_is := filled tree inside
  rw [show (Array.to_slice blocks).val = blocks.val by simp [Array.to_slice]] at output_is
  cases there : blocks.val[tree]? with
  | none => rw [there] at block_is; cases block_is
  | some block =>
    rw [there, Option.map_some, Option.some.injEq] at block_is
    rw [there, Option.map_some, block_is, blockHash_is_tweakableHash _ _ _ seeded.1 (short tree inside)] at output_is
    rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, output_is]
    rfl

/-! ## The bytes of a signature -/

theorem slice_of_slice (bytes : List Nat) (first last start stop : Nat) (inside : first + stop ≤ last) :
    slice (slice bytes first last) start stop = slice bytes (first + start) (first + stop) := by
  rw [slice, slice, slice, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

theorem tree_signature_size_spec : params.FORS_TREE_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 224 ⦄ := by
  have height := fors_height
  have hash_bytes := hash_size
  have wide := small_cast params.SPHX_FORS_HEIGHT (by omega)
  unfold params.FORS_TREE_SIGNATURE_SIZE_BYTES
  simp only [lift, bind_ok]
  step as ⟨ values, values_are ⟩
  apply WP.spec_mono (Usize.mul_spec (x := params.HASH_SIZE_BYTES) (y := values) (by scalar_tac))
  intro size size_is
  rw [size_is, hash_bytes, values_are, wide, height]

/-- The part of a FORS signature that belongs to a tree. -/
def treeSignature (signature : List Nat) (tree : Nat) : List Nat := slice signature (tree * 224) ((tree + 1) * 224)

/-- `levels` levels of the climb of a tree in `fors_pubkey_from_sig`, from its leaf. -/
def forsClimb (signature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex levels : Nat) : List Nat :=
  (List.range levels).foldl (fun node level =>
    tweakableHash pkSeed (forsTreeAddress layer treeAddress keypairIndex (level + 1) (treeIndex / 2 ^ (level + 1)))
      (orderedChildren (treeIndex / 2 ^ level) node (slice signature (16 * (level + 1)) (16 * (level + 1) + 16))))
    (tweakableHash pkSeed (forsTreeAddress layer treeAddress keypairIndex 0 treeIndex) (slice signature 0 16))

theorem forsClimb_next (signature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex level : Nat) :
    forsClimb signature pkSeed layer treeAddress keypairIndex treeIndex (level + 1)
      = tweakableHash pkSeed (forsTreeAddress layer treeAddress keypairIndex (level + 1) (treeIndex / 2 ^ (level + 1)))
          (orderedChildren (treeIndex / 2 ^ level)
            (forsClimb signature pkSeed layer treeAddress keypairIndex treeIndex level)
            (slice signature (16 * (level + 1)) (16 * (level + 1) + 16))) := by
  rw [forsClimb, List.range_succ, List.foldl_concat]
  rfl

theorem forsClimb_all (signature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex : Nat) :
    forsClimb signature pkSeed layer treeAddress keypairIndex treeIndex 13
      = forsTreeRoot signature pkSeed layer treeAddress keypairIndex treeIndex := rfl

theorem forsClimb_length (signature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex level : Nat) :
    (forsClimb signature pkSeed layer treeAddress keypairIndex treeIndex level).length = 16 := by
  cases level with
  | zero => exact ChainOrder.tweakableHash_length _ _ _
  | succ level => rw [forsClimb_next]; exact ChainOrder.tweakableHash_length _ _ _

theorem forsTreeAddress_length (layer treeAddress keypairIndex height index : Nat) :
    (forsTreeAddress layer treeAddress keypairIndex height index).length = 22 := by
  simp [forsTreeAddress, packAddress, bigEndian_length]

theorem orderedChildren_length (index : Nat) (node sibling : List Nat) :
    (orderedChildren index node sibling).length = node.length + sibling.length := by
  unfold orderedChildren
  split
  · exact List.length_append
  · rw [List.length_append, Nat.add_comm]

/-! ## The climb of the ten trees -/

section
variable (signature : Slice Std.U8) (signature_length : signature.length = 2240)
  (indexes : Array Std.U32 10#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32) (pkSeed : List Nat)

/-- The address of the node of a tree at a height above its revealed leaf. -/
def nodeAddress (height number : Nat) : List Nat :=
  forsTreeAddress tree.height.val tree.index.val keypairIndex.val height (leafIndexOf indexes number / 2 ^ height)

/-- The node of a tree after `level` levels. -/
def nodeAfter (level number : Nat) : List Nat :=
  forsClimb (treeSignature (byteValues signature.val) number) pkSeed tree.height.val tree.index.val keypairIndex.val
    (leafIndexOf indexes number) level

/-- The preimage revealed in a tree. -/
def preimageOf (number : Nat) : List Nat := slice (treeSignature (byteValues signature.val) number) 0 16

/-- The two children of the next node of a tree. -/
def childrenAt (level number : Nat) : List Nat :=
  orderedChildren (leafIndexOf indexes number / 2 ^ level) (nodeAfter signature indexes tree keypairIndex pkSeed level number)
    (slice (treeSignature (byteValues signature.val) number) (16 * (level + 1)) (16 * (level + 1) + 16))

include signature_length

theorem treeSignature_length (number : Nat) (inside : number < 10) :
    (treeSignature (byteValues signature.val) number).length = 224 := by
  have same_length : (byteValues signature.val).length = signature.length := byteValues_length signature.val
  rw [treeSignature, slice_length _ _ _ (by omega)]
  omega

/-- The leaves: `F` of each preimage revealed. -/
theorem leaf_blocks_spec (blocks : Array (Array Std.U8 64#usize) 10#usize) :
    trees.climb_fors_trees_loop0 signature indexes tree keypairIndex blocks 0#usize ⦃ result =>
      Filled result (nodeAddress indexes tree keypairIndex 0) (preimageOf signature) 10 ⦄ := by
  have count := fors_count
  unfold trees.climb_fors_trees_loop0
  apply loop.spec_decr_nat (fun current => 10 - current.2.val)
    (fun current => current.2.val ≤ 10 ∧
      Filled current.1 (nodeAddress indexes tree keypairIndex 0) (preimageOf signature) current.2.val)
  · rintro ⟨current, number⟩ ⟨number_low, filled⟩
    unfold trees.climb_fors_trees_loop0.body
    dsimp only at number_low filled ⊢
    split
    · rename_i below
      have inside : number.val < 10 := by
        have : number.val < params.SPHX_FORS_COUNT.val := below
        omega
      apply WP.spec_bind tree_signature_size_spec
      intro size size_is
      apply WP.spec_bind (Usize.mul_spec (x := size) (y := number) (by rw [size_is]; scalar_tac))
      intro firstByte firstByte_is
      rw [size_is] at firstByte_is
      apply WP.spec_bind (hash_value_at_spec signature firstByte (by omega))
      intro preimage preimage_is
      obtain ⟨leafIndex, leafIndex_is, leafIndex_value⟩ := leafIndex_read indexes number inside
      simp only [leafIndex_is, bind_ok]
      apply WP.spec_bind (fors_tree_spec tree keypairIndex _)
      intro leafAddress leafAddress_is
      apply WP.spec_bind (f_block_spec leafAddress preimage)
      intro block block_is
      obtain ⟨next, next_is, next_filled⟩ := one_more_filled current _ _ number block filled inside (by
        rw [block_is, leafAddress_is, preimage_is, nodeAddress, preimageOf, treeSignature,
          slice_of_slice _ _ _ _ _ (by omega), leafIndex_value, firstByte_is, Nat.pow_zero, Nat.div_one,
          Nat.mul_comm 224, Nat.add_zero]
        rfl)
      simp only [next_is, bind_ok]
      step as ⟨ nextNumber, nextNumber_is ⟩
      rw [nextNumber_is]
      exact ⟨by omega, next_filled, by omega⟩
    · rename_i not_below
      have all : number.val = 10 := by
        have : ¬ number.val < params.SPHX_FORS_COUNT.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [← all]
      exact filled
  · exact ⟨by simp, fun number below => absurd below (by simp)⟩

/-- The blocks of one more level: `H` of the two children of each parent. -/
theorem parent_blocks_spec (level : Std.U32) (level_inside : level.val < 13)
    (blocks : Array (Array Std.U8 64#usize) 10#usize) (nodes : Array (Array Std.U8 16#usize) 10#usize)
    (nodes_are : ∀ number, number < 10 → valueOf (Array.to_slice nodes) number
      = nodeAfter signature indexes tree keypairIndex pkSeed level.val number) :
    trees.ForsLevel.fill_parent_blocks { level := level, tree := tree, keypair_index := keypairIndex } blocks nodes
      signature indexes ⦃ result =>
      Filled result (nodeAddress indexes tree keypairIndex (level.val + 1))
        (childrenAt signature indexes tree keypairIndex pkSeed level.val) 10 ⦄ := by
  have count := fors_count
  have hash_bytes := hash_size
  have wide := small_cast level (by omega)
  unfold trees.ForsLevel.fill_parent_blocks
  simp only [lift, bind_ok]
  step as ⟨ place, place_is ⟩
  apply WP.spec_bind (Usize.mul_spec (x := params.HASH_SIZE_BYTES) (y := place) (by scalar_tac))
  intro placeInTree placeInTree_is
  rw [hash_bytes, place_is, wide] at placeInTree_is
  unfold trees.ForsLevel.fill_parent_blocks_loop
  apply loop.spec_decr_nat (fun current => 10 - current.2.val)
    (fun current => current.2.val ≤ 10 ∧
      Filled current.1 (nodeAddress indexes tree keypairIndex (level.val + 1))
        (childrenAt signature indexes tree keypairIndex pkSeed level.val) current.2.val)
  · rintro ⟨current, number⟩ ⟨number_low, filled⟩
    unfold trees.ForsLevel.fill_parent_blocks_loop.body
    dsimp only at number_low filled ⊢
    split
    · rename_i below
      have inside : number.val < 10 := by
        have : number.val < params.SPHX_FORS_COUNT.val := below
        omega
      apply WP.spec_bind tree_signature_size_spec
      intro size size_is
      apply WP.spec_bind (Usize.mul_spec (x := size) (y := number) (by rw [size_is]; scalar_tac))
      intro treeStart treeStart_is
      rw [size_is] at treeStart_is
      apply WP.spec_bind (Usize.add_spec (x := treeStart) (y := placeInTree) (by scalar_tac))
      intro firstByte firstByte_is
      apply WP.spec_bind (hash_value_at_spec signature firstByte (by omega))
      intro sibling sibling_is
      obtain ⟨leafIndex, leafIndex_is, leafIndex_value⟩ := leafIndex_read indexes number inside
      simp only [leafIndex_is, bind_ok]
      step as ⟨ parentHeight, parentHeight_is ⟩
      step as ⟨ parentIndex, parentIndex_is ⟩
      apply WP.spec_bind (fors_tree_spec tree keypairIndex _)
      intro parent parent_is
      step as ⟨ nodeIndex, nodeIndex_is ⟩
      have nodeIndex_value : (core.convert.num.FromU64U32.from nodeIndex).val
          = leafIndexOf indexes number.val / 2 ^ level.val := by
        rw [← Nat.shiftRight_eq_div_pow, ← leafIndex_value, ← nodeIndex_is]
        simp
      simp only [lift, bind_ok]
      apply WP.spec_bind (Fxmss.side_spec _)
      intro side side_is
      rw [nodeIndex_value] at side_is
      obtain ⟨node, node_read, node_is⟩ := Xmss.value_read nodes number (by simpa using inside)
      simp only [node_read, bind_ok]
      apply WP.spec_bind (Xmss.ordered_children_spec _ node sibling side side_is)
      rintro ⟨left, right⟩ children_are
      simp only [uncurry_apply_pair]
      dsimp only at children_are
      apply WP.spec_bind (h_block_spec parent left right)
      intro block block_is
      have first_at : firstByte.val = number.val * 224 + 16 * (level.val + 1) := by omega
      obtain ⟨next, next_is, next_filled⟩ := one_more_filled current _ _ number block filled inside (by
        rw [block_is, parent_is, children_are, node_is, nodes_are number.val inside, sibling_is, nodeAddress, childrenAt,
          treeSignature, slice_of_slice _ _ _ _ _ (by omega), first_at, parentIndex_is, parentHeight_is,
          Nat.shiftRight_eq_div_pow, leafIndex_value, Nat.add_assoc (number.val * 224)])
      simp only [next_is, bind_ok]
      step as ⟨ nextNumber, nextNumber_is ⟩
      rw [nextNumber_is]
      exact ⟨by omega, next_filled, by omega⟩
    · rename_i not_below
      have all : number.val = 10 := by
        have : ¬ number.val < params.SPHX_FORS_COUNT.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [← all]
      exact filled
  · exact ⟨by simp, fun number below => absurd below (by simp)⟩

theorem preimage_length (number : Nat) (inside : number < 10) : (preimageOf signature number).length = 16 := by
  rw [preimageOf, slice_length _ _ _ (by rw [treeSignature_length signature signature_length number inside]; omega)]

theorem children_length (level number : Nat) (level_inside : level < 13) (inside : number < 10) :
    (childrenAt signature indexes tree keypairIndex pkSeed level number).length = 32 := by
  rw [childrenAt, orderedChildren_length, nodeAfter, forsClimb_length,
    slice_length _ _ _ (by rw [treeSignature_length signature signature_length number inside]; omega)]
  omega

/-- What the climb of the ten trees keeps true. -/
def AllClimbed (current : tweakable.TweakableHash × Array (Array Std.U8 64#usize) 10#usize
    × Array (Array Std.U8 16#usize) 10#usize × Std.U32) : Prop :=
  let (hashes, _, nodes, level) := current
  level.val ≤ 13 ∧ Seeded hashes pkSeed ∧ ∀ number, number < 10 →
    valueOf (Array.to_slice nodes) number = nodeAfter signature indexes tree keypairIndex pkSeed level.val number

theorem climb_loop_spec (hashes : tweakable.TweakableHash) (blocks : Array (Array Std.U8 64#usize) 10#usize)
    (nodes : Array (Array Std.U8 16#usize) 10#usize) (seeded : Seeded hashes pkSeed)
    (leaves_are : ∀ number, number < 10 →
      valueOf (Array.to_slice nodes) number = nodeAfter signature indexes tree keypairIndex pkSeed 0 number) :
    trees.climb_fors_trees_loop1 hashes signature indexes tree keypairIndex blocks nodes 0#u32 ⦃ result =>
      Seeded result.1 pkSeed ∧ ∀ number, number < 10 →
        valueOf (Array.to_slice result.2) number = nodeAfter signature indexes tree keypairIndex pkSeed 13 number ⦄ := by
  have height := fors_height
  unfold trees.climb_fors_trees_loop1
  apply loop.spec_decr_nat (fun current => 13 - current.2.2.2.val) (AllClimbed signature indexes tree keypairIndex pkSeed)
  · rintro ⟨currentHashes, currentBlocks, currentNodes, level⟩ climbed
    unfold AllClimbed at climbed
    dsimp only at climbed
    obtain ⟨level_low, current_seeded, nodes_are⟩ := climbed
    unfold trees.climb_fors_trees_loop1.body
    dsimp only
    split
    · rename_i below
      have inside : level.val < 13 := by
        have : level.val < params.SPHX_FORS_HEIGHT.val := below
        omega
      apply WP.spec_bind (parent_blocks_spec signature signature_length indexes tree keypairIndex pkSeed level inside
        currentBlocks currentNodes nodes_are)
      intro parentBlocks parentBlocks_are
      simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
      apply WP.spec_bind (hash_of_each_tree currentHashes parentBlocks currentNodes _ _ pkSeed current_seeded
        parentBlocks_are (fun number number_inside => by
          rw [List.length_append, nodeAddress, forsTreeAddress_length,
            children_length signature signature_length indexes tree keypairIndex pkSeed _ _ inside number_inside]
          omega))
      rintro ⟨nextHashes, outputs⟩ ⟨next_seeded, outputs_length, outputs_are⟩
      simp only [uncurry_apply_pair]
      dsimp only at next_seeded outputs_length outputs_are
      step as ⟨ nextLevel, nextLevel_is ⟩
      refine ⟨?_, by omega⟩
      unfold AllClimbed
      dsimp only
      refine ⟨by omega, next_seeded, fun number number_inside => ?_⟩
      have same_values : valueOf (Array.to_slice (Array.from_slice currentNodes outputs)) number = valueOf outputs number := by
        rw [valueOf, valueOf, show (Array.to_slice (Array.from_slice currentNodes outputs)).val
          = (Array.from_slice currentNodes outputs).val by simp [Array.to_slice],
          Array.from_slice_val _ _ (by simpa using outputs_length)]
      rw [same_values, outputs_are number number_inside, nextLevel_is, nodeAfter, forsClimb_next]
      rfl
    · rename_i not_below
      have all : level.val = 13 := by
        have : ¬ level.val < params.SPHX_FORS_HEIGHT.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [← all]
      exact ⟨current_seeded, nodes_are⟩
  · unfold AllClimbed
    dsimp only
    exact ⟨by simp, seeded, leaves_are⟩

/-- **`climb_fors_trees` gives the public key of the BIP**, from the leaves that the indexes choose. -/
theorem climb_fors_trees_spec (hashes : tweakable.TweakableHash) (seeded : Seeded hashes pkSeed) :
    trees.climb_fors_trees hashes signature indexes tree keypairIndex ⦃ result =>
      byteValues result.1.val
        = tweakableHash pkSeed (forsRootsAddress tree.height.val tree.index.val keypairIndex.val)
            ((List.range 10).map (nodeAfter signature indexes tree keypairIndex pkSeed 13)).flatten ∧
      Seeded result.2 pkSeed ⦄ := by
  unfold trees.climb_fors_trees
  dsimp only
  apply WP.spec_bind (leaf_blocks_spec signature signature_length indexes tree keypairIndex _)
  intro leafBlocks leafBlocks_are
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  apply WP.spec_bind (hash_of_each_tree hashes leafBlocks _ _ _ pkSeed seeded leafBlocks_are
    (fun number number_inside => by
      rw [List.length_append, nodeAddress, forsTreeAddress_length,
        preimage_length signature signature_length number number_inside]
      omega))
  rintro ⟨hashes1, leaves⟩ ⟨seeded1, leaves_length, leaves_are⟩
  simp only [uncurry_apply_pair]
  dsimp only at seeded1 leaves_length leaves_are
  apply WP.spec_bind (climb_loop_spec signature signature_length indexes tree keypairIndex pkSeed hashes1 leafBlocks _
    seeded1 (fun number number_inside => by
      rw [valueOf, show (Array.to_slice (Array.from_slice (Array.repeat 10#usize (Array.repeat 16#usize 0#u8)) leaves)).val
          = (Array.from_slice (Array.repeat 10#usize (Array.repeat 16#usize 0#u8)) leaves).val by simp [Array.to_slice],
        Array.from_slice_val _ _ (by simpa using leaves_length)]
      change valueOf leaves number = _
      rw [leaves_are number number_inside, nodeAddress, Nat.pow_zero, Nat.div_one]
      rfl))
  rintro ⟨hashes2, roots⟩ ⟨seeded2, roots_are⟩
  simp only [uncurry_apply_pair]
  dsimp only at seeded2 roots_are
  apply WP.spec_bind (fors_roots_spec tree keypairIndex)
  intro rootsAddress rootsAddress_is
  apply WP.spec_bind (joined_values_spec 160#usize roots (by simp))
  intro joined joined_is
  apply WP.spec_mono (compress_values_spec hashes2 rootsAddress (Array.to_slice joined) pkSeed seeded2
    (by simp [Array.to_slice]))
  rintro ⟨publicKey, hashes3⟩ ⟨publicKey_is, seeded3⟩
  dsimp only at publicKey_is seeded3 ⊢
  refine ⟨?_, seeded3⟩
  have ten_roots : (Array.to_slice roots).length = 10 := by simp [Array.to_slice]
  rw [publicKey_is, rootsAddress_is, to_slice_values, joined_is,
    show roots.val = (Array.to_slice roots).val by simp [Array.to_slice], joinedValues_of_slice, ten_roots]
  congr 2
  exact List.map_congr_left fun number member => roots_are number (List.mem_range.mp member)

end

/-- **`fors_public_key_from_signature` is `fors_pubkey_from_sig` of the BIP.** -/
theorem fors_public_key_from_signature_spec (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (messageDigest : Array Std.U8 17#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32)
    (pkSeed : List Nat) (seeded : Seeded hashes pkSeed) (signature_length : signature.bytes.length = 2240) :
    trees.fors_public_key_from_signature hashes signature messageDigest tree keypairIndex ⦃ result =>
      byteValues result.1.val = forsPublicKeyFromSignature (byteValues signature.bytes.val)
        (byteValues messageDigest.val) pkSeed tree.height.val tree.index.val keypairIndex.val ∧
      Seeded result.2 pkSeed ⦄ := by
  unfold trees.fors_public_key_from_signature
  apply WP.spec_bind (fors_leaf_indexes_spec messageDigest)
  intro indexes indexes_are
  apply WP.spec_mono (climb_fors_trees_spec signature.bytes signature_length indexes tree keypairIndex pkSeed hashes seeded)
  rintro ⟨publicKey, after⟩ ⟨publicKey_is, seeded_after⟩
  dsimp only at publicKey_is seeded_after ⊢
  refine ⟨?_, seeded_after⟩
  rw [publicKey_is, forsPublicKeyFromSignature]
  congr 2
  apply List.map_congr_left
  intro number member
  have inside : number < 10 := List.mem_range.mp member
  rw [nodeAfter, indexes_are number inside, forsClimb_all]
  rfl

end ShrincsProofs.Rust.Fors
