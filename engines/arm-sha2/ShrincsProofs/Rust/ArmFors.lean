/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key of a FORS signature, computed whole in the registers (`ForsKeyFromSignature::run` of
`src/arm_tweakable.rs`), as Aeneas translated it: eight trees climb four at a time, the last two together, and the roots
are hashed together.
-/
import ShrincsProofs.Rust.ArmPairs
import ShrincsProofs.Rust.ArmClimb
import ShrincsProofs.Rust.ArmKeys
import ShrincsProofs.Rust.StatelessAddresses
import ShrincsProofs.Rust.WholeForests

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.ArmMessages
open ShrincsProofs.Rust.ArmNodes ShrincsProofs.Rust.ArmVectors ShrincsProofs.Rust.ArmGroups ShrincsProofs.Rust.ArmPairs
open ShrincsProofs.Rust.ArmClimb ShrincsProofs.Rust.ArmCompress ShrincsProofs.Rust.ArmKeys ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Tails ShrincsProofs.Rust.WholeKeys
open ShrincsProofs.Rust.WholeForests ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.ArmWhole
open ShrincsProofs.Rust.EngineCounts ShrincsProofs.Rust.StatelessAddresses

namespace ShrincsProofs.Rust.ArmFors

open bitcoin2050_shrincs

/-! ## What the trees hold -/

/-- The index of the leaf that each tree reveals. -/
def numberIn (indexes : Array Std.U32 10#usize) (tree : Nat) : Nat := (indexes.val.map (·.val)).getD tree 0

/-- The value of a tree at a height: the revealed one, then the siblings of its path. -/
def treeValue (trees : Array (Array (Array Std.U8 16#usize) 14#usize) 10#usize) (tree height : Nat) : List Nat :=
  (((trees.val[tree]?).bind fun values => values.val[height]?).map fun value => byteValues value.val).getD []

/-- The bytes of the register of one tree. -/
def nodeOf {count : Std.Usize} (nodes : Array Arm.Register count) (tree : Nat) : List Nat :=
  ((nodes.val[tree]?).map registerBytes).getD []

theorem number_there (indexes : Array Std.U32 10#usize) (tree : Std.Usize) (inside : tree.val < 10) :
    ∃ index, Array.index_usize indexes tree = ok index ∧ index.val = numberIn indexes tree.val := by
  have there := List.getElem?_eq_getElem (l := indexes.val) (i := tree.val) (by simpa using inside)
  exact ⟨_, array_read _ _ _ there, by rw [numberIn, List.getD_eq_getElem?_getD, List.getElem?_map, there]; rfl⟩

theorem value_there (trees : Array (Array (Array Std.U8 16#usize) 14#usize) 10#usize) (tree height : Std.Usize)
    (inside : tree.val < 10) (low : height.val < 14) :
    ∃ values value, Array.index_usize trees tree = ok values ∧ Array.index_usize values height = ok value ∧
      byteValues value.val = treeValue trees tree.val height.val := by
  have in_trees : tree.val < trees.val.length := by simpa using inside
  have there := List.getElem?_eq_getElem in_trees
  have here := List.getElem?_eq_getElem (l := trees.val[tree.val].val) (i := height.val) (by simpa using low)
  exact ⟨_, _, array_read _ _ _ there, array_read _ _ _ here, by rw [treeValue, there, Option.bind_some, here]; rfl⟩

theorem node_there {count : Std.Usize} (nodes : Array Arm.Register count) (tree : Std.Usize) (inside : tree.val < count.val) :
    ∃ node, nodes.val[tree.val]? = some node ∧ Array.index_usize nodes tree = ok node ∧
      registerBytes node = nodeOf nodes tree.val := by
  have there := List.getElem?_eq_getElem (l := nodes.val) (i := tree.val) (by simpa using inside)
  exact ⟨_, there, array_read _ _ _ there, by rw [nodeOf, there]; rfl⟩

/-- **The children of the next node of a tree**, in their order. -/
theorem children_spec (self : arm_tweakable.Trees) (node : Arm.Register) (tree : Std.Usize) (height : Std.U8)
    (inside : tree.val < 10) (some_height : 1 ≤ height.val) (low : height.val < 14) :
    arm_tweakable.Trees.children self node tree height ⦃ pair => ∃ left right, pair = Array.make 2#usize [left, right] ∧
      registerBytes left ++ registerBytes right
        = hashedAt (numberIn self.leaf_indexes tree.val) (treeValue self.values tree.val) height.val
            (registerBytes node) ⦄ := by
  have height_cast : (core.convert.num.FromUsizeU8.from height).val = height.val := by simp
  obtain ⟨values, value, values_is, value_is, value_bytes⟩ := value_there self.values tree
    (core.convert.num.FromUsizeU8.from height) inside (by omega)
  obtain ⟨index, index_is, index_value⟩ := number_there self.leaf_indexes tree inside
  obtain ⟨sibling, sibling_is, sibling_bytes⟩ := value_of_spec (load_value_spec value)
  have below : tree < 10#usize := by scalar_tac
  unfold arm_tweakable.Trees.children
  simp only [massert, below, ↓reduceIte, lift, bind_ok, values_is, value_is, sibling_is, index_is]
  step as ⟨ before, before_is ⟩
  step as ⟨ parent, parent_is ⟩
  apply WP.spec_mono (ordered_spec node sibling parent)
  rintro pair ⟨left, right, rfl, bytes_are⟩
  refine ⟨left, right, rfl, ?_⟩
  rw [bytes_are, hashedAt, ite_eq_right (by omega), sibling_bytes, value_bytes, height_cast, parent_is, index_value,
    Nat.shiftRight_eq_div_pow]
  congr 3

/-! ## The nodes, put back -/

/-- Registers written in a part of an array. -/
theorem written_between {count : Std.Usize} (nodes : Array Arm.Register count) (source : Array Arm.Register 4#usize)
    (first stop : Std.Usize) (stop_is : stop.val = first.val + 4) (inside : stop.val ≤ count.val) :
    ∃ lent back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Arm.Register)) nodes { start := first, «end» := stop }
        = ok (lent, back) ∧ lent.length = 4 ∧
      (back (Array.to_slice source)).val = nodes.val.take first.val ++ source.val ++ nodes.val.drop stop.val := by
  have nodes_length : nodes.val.length = count.val := by simp
  have source_length : source.val.length = 4 := by simp
  have bounds : first ≤ stop ∧ stop.val ≤ (Array.to_slice nodes).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, bounds, and_self, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp only [Slice.length, Slice.from_val, List.slice, Array.to_slice, List.length_take, List.length_drop]
    omega
  · have all : min source.val.length (nodes.val.length - first.val) = source.val.length := by omega
    have after : first.val + source.val.length = stop.val := by omega
    rw [Array.from_slice_val]
    · simp only [Slice.from_val, Array.to_slice, List.setSlice!, all, List.take_length, after]
    · simp [Array.to_slice, nodes_length]

theorem written_after (nodes : Array Arm.Register 10#usize) (source : Array Arm.Register 2#usize) (first : Std.Usize)
    (first_is : first.val = 8) :
    ∃ lent back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Arm.Register)) nodes { start := first }
        = ok (lent, back) ∧ lent.length = 2 ∧
      (back (Array.to_slice source)).val = nodes.val.take 8 ++ source.val := by
  have nodes_length : nodes.val.length = 10 := by simp
  have source_length : source.val.length = 2 := by simp
  have bounds : first.val ≤ (Array.to_slice nodes).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, bounds, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · have dropped : ((Array.to_slice nodes).drop first).val = nodes.val.drop first.val := by simp [Slice.drop, Array.to_slice]
    have size := congrArg List.length dropped
    rw [List.length_drop] at size
    exact size.trans (by omega)
  · rw [Array.from_slice_val]
    · simp [Slice.from_val, Array.to_slice, List.setSlice!, first_is, nodes_length, source_length]
    · simp [Array.to_slice, nodes_length]

theorem copied {count : Nat} (destination source : Slice Arm.Register) (destination_length : destination.length = count)
    (source_length : source.length = count) : core.slice.Slice.copy_from_slice
      core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreMarkerCopy destination source = ok source := by
  have lengths : destination.len = source.len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val]; omega
  simp [core.slice.Slice.copy_from_slice, lengths]

/-- The children of four trees. -/
theorem children_of_four_spec (self : arm_tweakable.Trees) (nodes : Array Arm.Register 4#usize) (first : Std.Usize)
    (height : Std.U8) (inside : first.val + 4 ≤ 10) (some_height : 1 ≤ height.val) (low : height.val < 14) :
    arm_tweakable.Trees.children_of_four self nodes first height ⦃ pair => ∃ lefts rights,
      pair = Array.make 2#usize [lefts, rights] ∧ ∀ (lane : Nat) (left right : Arm.Register), lane < 4 →
        lefts.val[lane]? = some left → rights.val[lane]? = some right → registerBytes left ++ registerBytes right
          = hashedAt (numberIn self.leaf_indexes (first.val + lane)) (treeValue self.values (first.val + lane)) height.val
              (nodeOf nodes lane) ⦄ := by
  have four : arm_hashes.LANES.val = 4 := by simp [arm_hashes.LANES, arm_vectors.WORDS_PER_VECTOR]
  have read0 : Array.index_usize (Array.repeat 2#usize nodes) 0#usize = ok nodes := array_read _ _ _ rfl
  have read1 : Array.index_usize (Array.repeat 2#usize nodes) 1#usize = ok nodes := array_read _ _ _ rfl
  unfold arm_tweakable.Trees.children_of_four arm_tweakable.Trees.children_of_four_loop
  simp only [read0, read1, bind_ok]
  refine WP.spec_bind (Pₘ := fun result : Array Arm.Register 4#usize × Array Arm.Register 4#usize =>
    ∀ (lane : Nat) (left right : Arm.Register), lane < 4 →
        result.1.val[lane]? = some left → result.2.val[lane]? = some right → registerBytes left ++ registerBytes right
          = hashedAt (numberIn self.leaf_indexes (first.val + lane)) (treeValue self.values (first.val + lane)) height.val
              (nodeOf nodes lane)) ?_ ?_
  · apply loop.spec_decr_nat (fun current => 4 - current.2.2.val) (fun current => current.2.2.val ≤ 4 ∧
      ∀ (lane : Nat) (left right : Arm.Register), lane < current.2.2.val →
        current.1.val[lane]? = some left → current.2.1.val[lane]? = some right → registerBytes left ++ registerBytes right
          = hashedAt (numberIn self.leaf_indexes (first.val + lane)) (treeValue self.values (first.val + lane)) height.val
              (nodeOf nodes lane))
    · rintro ⟨lefts, rights, lane⟩ ⟨within, done⟩
      dsimp only at within done ⊢
      unfold arm_tweakable.Trees.children_of_four_loop.body
      by_cases below : lane < arm_hashes.LANES
      · have lane_low : lane.val < 4 := by scalar_tac
        obtain ⟨node, _, node_is, node_bytes⟩ := node_there nodes lane (by simpa using lane_low)
        obtain ⟨next, next_is, next_value⟩ := next_index lane arm_hashes.LANES (by omega)
        have left_there := List.getElem?_eq_getElem (l := lefts.val) (i := lane.val) (by simpa using lane_low)
        have right_there := List.getElem?_eq_getElem (l := rights.val) (i := lane.val) (by simpa using lane_low)
        simp only [below, ↓reduceIte, node_is, bind_ok]
        step as ⟨ tree, tree_is ⟩
        apply WP.spec_bind (children_spec ⟨self.leaf_indexes, self.values⟩ node tree height (by omega) some_height low)
        rintro _ ⟨left, right, rfl, bytes_are⟩
        have left_is : Array.index_usize (Array.make 2#usize [left, right]) 0#usize = ok left := array_read _ _ _ rfl
        have right_is : Array.index_usize (Array.make 2#usize [left, right]) 1#usize = ok right := array_read _ _ _ rfl
        simp only [left_is, right_is, bind_ok, array_write _ _ _ _ left_there, array_write _ _ _ _ right_there, next_is,
          WP.spec_ok]
        refine ⟨by scalar_tac, fun other otherLeft otherRight other_low first_is second_is => ?_, by scalar_tac⟩
        rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set] at first_is second_is
        by_cases same : lane.val = other
        · subst same
          simp at first_is second_is
          rw [← first_is.2, ← second_is.2, bytes_are, node_bytes, tree_is]
        · rw [ite_eq_right same] at first_is second_is
          exact done other _ _ (by omega) first_is second_is
      · simp only [below, ↓reduceIte, WP.spec_ok]
        exact fun other left right other_low => done other left right (by scalar_tac)
    · exact ⟨Nat.zero_le _, fun lane _ _ lane_low => absurd lane_low (Nat.not_lt_zero _)⟩
  · rintro ⟨lefts, rights⟩ are
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨lefts, rights, rfl, are⟩

/-! ## One height of four trees -/

theorem read_back (nodes source : List Arm.Register) (first count tree : Nat) (all : nodes.length = 10)
    (source_length : source.length = count) (inside : first + count ≤ 10) :
    (nodes.take first ++ source ++ nodes.drop (first + count))[tree]?
      = if first ≤ tree ∧ tree < first + count then source[tree - first]? else nodes[tree]? := by
  rw [List.append_assoc, List.getElem?_append, List.length_take, all, Nat.min_eq_left (by omega)]
  by_cases before : tree < first
  · rw [ite_eq_left before, ite_eq_right (by omega), List.getElem?_take, ite_eq_left before]
  · rw [ite_eq_right before, List.getElem?_append, source_length]
    by_cases within : tree < first + count
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem?_drop]
      congr 1
      omega

/-- What one more height of a tree hashes, after the state. -/
def tailAt (first : List Nat) (trees : arm_tweakable.Trees) (height : Nat) (tree : Nat) (node : List Nat) : List Nat :=
  first ++ (bigEndian 2 height ++ bigEndian 4 (numberIn trees.leaf_indexes tree / 2 ^ height))
    ++ hashedAt (numberIn trees.leaf_indexes tree) (treeValue trees.values tree) height node

theorem climb_four_spec (self : arm_tweakable.Trees) (head : arm_hashes.Head) (start : HashWords) (first16 : List Nat)
    (good : HeadOf start first16 head) (first_length : first16.length = 16) (height : Std.U8) (low : height.val < 14)
    (nodes : Array Arm.Register 10#usize) (first : Std.Usize) (inside : first.val + 4 ≤ 10) :
    arm_tweakable.Trees.climb_four self head height nodes first ⦃ result => ∀ tree, tree < 10 →
      nodeOf result tree = if first.val ≤ tree ∧ tree < first.val + 4
        then tailHash start (tailAt first16 self height.val tree (nodeOf nodes tree)) else nodeOf nodes tree ⦄ := by
  have four : arm_hashes.LANES.val = 4 := by simp [arm_hashes.LANES, arm_vectors.WORDS_PER_VECTOR]
  obtain ⟨n0, _, n0_is, n0_bytes⟩ := node_there nodes first (by simp; omega)
  obtain ⟨i0, i0_is, i0_value⟩ := number_there self.leaf_indexes first (by omega)
  unfold arm_tweakable.Trees.climb_four
  simp only [n0_is, i0_is, bind_ok]
  step as ⟨ second, second_is ⟩
  obtain ⟨n1, _, n1_is, n1_bytes⟩ := node_there nodes second (by simp; omega)
  obtain ⟨i1, i1_is, i1_value⟩ := number_there self.leaf_indexes second (by omega)
  simp only [n1_is, i1_is, bind_ok]
  step as ⟨ third, third_is ⟩
  obtain ⟨n2, _, n2_is, n2_bytes⟩ := node_there nodes third (by simp; omega)
  obtain ⟨i2, i2_is, i2_value⟩ := number_there self.leaf_indexes third (by omega)
  simp only [n2_is, i2_is, bind_ok]
  step as ⟨ fourth, fourth_is ⟩
  obtain ⟨n3, _, n3_is, n3_bytes⟩ := node_there nodes fourth (by simp; omega)
  obtain ⟨i3, i3_is, i3_value⟩ := number_there self.leaf_indexes fourth (by omega)
  simp only [n3_is, i3_is, bind_ok]
  simp only [second_is, third_is, fourth_is] at n1_bytes n2_bytes n3_bytes i1_value i2_value i3_value
  let four_nodes : Array Arm.Register 4#usize := Array.make 4#usize [n0, n1, n2, n3]
  have nodes_are : ∀ (lane : Nat) (node : Arm.Register), lane < 4 → four_nodes.val[lane]? = some node →
      registerBytes node = nodeOf nodes (first.val + lane) := by
    intro lane node lane_low there
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;>
      (obtain rfl := Option.some.inj there; first | exact n0_bytes | exact n1_bytes | exact n2_bytes | exact n3_bytes)
  apply WP.spec_bind (ArmRounds.load_words_spec _); intro numbers numbers_are
  have number_is : ∀ lane, lane < 4 → (Arm.word numbers lane).toNat = numberIn self.leaf_indexes (first.val + lane) := by
    simp only [Arm.words, wordsOf, Array.make_val, List.map_cons, List.map_nil, List.cons.injEq, and_true] at numbers_are
    intro lane lane_low
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl
    · rw [numbers_are.1]; exact i0_value
    · rw [numbers_are.2.1]; exact i1_value
    · rw [numbers_are.2.2.1]; exact i2_value
    · rw [numbers_are.2.2.2]; exact i3_value
  simp only [lift, bind_ok]
  have height_cast : (core.convert.num.FromU32U8.from height).val = height.val := by simp
  apply WP.spec_bind (shifted_right_each numbers height (by omega)); intro shifted shifted_are
  apply WP.spec_bind (ends_of_four_spec _ shifted (by rw [height_cast]; omega))
  rintro _ ⟨word4, indexWords, rfl, ends_are⟩
  rw [height_cast] at ends_are
  have word4_there : Array.index_usize (Array.make 2#usize [word4, indexWords]) 0#usize = ok word4 := array_read _ _ _ rfl
  have index_there : Array.index_usize (Array.make 2#usize [word4, indexWords]) 1#usize = ok indexWords :=
    array_read _ _ _ rfl
  simp only [word4_there, index_there, bind_ok]
  apply WP.spec_bind (group_new_spec head word4); intro group group_good
  have end_is : ∀ lane, lane < 4 →
      bigEndian 4 (Arm.word word4 lane).toNat ++ bigEndian 2 (highHalf (Arm.word indexWords lane)).toNat
        = bigEndian 2 height.val ++ bigEndian 4 (numberIn self.leaf_indexes (first.val + lane) / 2 ^ height.val) := by
    intro lane lane_low
    rw [ends_are lane lane_low, shifted_are lane lane_low]
    beta_reduce
    rw [BitVec.toNat_ushiftRight, number_is lane lane_low, Nat.shiftRight_eq_div_pow]
  let tails (lane : Nat) : List Nat := tailAt first16 self height.val (first.val + lane) (nodeOf nodes (first.val + lane))
  refine WP.spec_bind (Pₘ := fun outputs : Array Arm.Register 4#usize => ∀ (place : Nat) (output : Arm.Register),
    outputs.val[place]? = some output → registerBytes output = tailHash start (tails place)) ?_ ?_
  · by_cases leaf : height = 0#u8
    · have none : height.val = 0 := by rw [leaf]; rfl
      rw [ite_eq_left leaf]
      refine hash_four_values_spec head start first16 good first_length group word4 indexWords group_good four_nodes tails ?_
      intro lane value lane_low value_is
      rw [end_is lane lane_low, nodes_are lane value lane_low value_is]
      simp only [tails, tailAt, hashedAt, none, ↓reduceIte]
    · have some_height : 1 ≤ height.val := by
        rcases Nat.eq_zero_or_pos height.val with none | some
        · exact absurd (UScalar.eq_of_val_eq none) leaf
        · exact some
      rw [ite_eq_right leaf]
      apply WP.spec_bind (children_of_four_spec self four_nodes first height inside some_height low)
      rintro _ ⟨lefts, rights, rfl, children_are⟩
      refine hash_four_pairs_spec head start first16 good first_length group word4 indexWords group_good lefts rights tails ?_
      intro lane left right lane_low left_is right_is
      have there := List.getElem?_eq_getElem (l := four_nodes.val) (i := lane) (by simpa using lane_low)
      have same : nodeOf four_nodes lane = nodeOf nodes (first.val + lane) := by
        rw [← nodes_are lane _ lane_low there, nodeOf, there]; rfl
      rw [end_is lane lane_low, children_are lane left right lane_low left_is right_is, same]
      rfl
  · intro hashed hashed_are
    step as ⟨ stop, stop_is ⟩
    rw [four] at stop_is
    obtain ⟨lent, back, lent_is, lent_length, written⟩ := written_between nodes hashed first stop stop_is (by simp; omega)
    simp only [lent_is, bind_ok, uncurry_apply_pair, copied lent (Array.to_slice hashed) lent_length (by simp), WP.spec_ok]
    intro tree tree_low
    rw [nodeOf, written, stop_is, read_back _ _ _ 4 tree (by simp) (by simp) inside]
    by_cases within : first.val ≤ tree ∧ tree < first.val + 4
    · rw [ite_eq_left within, ite_eq_left within]
      have there := List.getElem?_eq_getElem (l := hashed.val) (i := tree - first.val) (by simp; omega)
      have value := hashed_are _ _ there
      rw [there, Option.map_some, Option.getD_some]
      have place : first.val + (tree - first.val) = tree := by omega
      simpa only [tails, place] using value
    · rw [ite_eq_right within, ite_eq_right within]
      rfl

/-! ## One height of the last two trees -/

theorem trees_in_groups_is : arm_tweakable.TREES_IN_GROUPS = ok 8#usize := by
  obtain ⟨eight, eight_is, eight_value⟩ := value_of_spec
    (UScalar.sub_spec (x := 10#usize) (y := 2#usize) (by decide))
  simp only [arm_tweakable.TREES_IN_GROUPS, params.SPHX_FORS_COUNT, eight_is]
  exact congrArg ok (by scalar_tac)

theorem tree_values_is : whole_constructions.FORS_TREE_VALUES = ok 14#usize := by
  have height : (UScalar.cast .Usize 13#u32 : Std.Usize) = 13#usize := by scalar_tac
  obtain ⟨more, more_is, more_value⟩ := next_index 13#usize 14#usize (by decide)
  simp only [whole_constructions.FORS_TREE_VALUES, params.SPHX_FORS_HEIGHT, lift, bind_ok, height, more_is]
  exact congrArg ok (by scalar_tac)

theorem climb_last_two_spec (self : arm_tweakable.Trees) (head : arm_hashes.Head) (start : HashWords) (first16 : List Nat)
    (good : HeadOf start first16 head) (first_length : first16.length = 16) (height : Std.U8) (low : height.val < 14)
    (nodes : Array Arm.Register 10#usize) :
    arm_tweakable.Trees.climb_last_two self head height nodes ⦃ result => ∀ tree, tree < 10 →
      nodeOf result tree = if 8 ≤ tree ∧ tree < 8 + 2
        then tailHash start (tailAt first16 self height.val tree (nodeOf nodes tree)) else nodeOf nodes tree ⦄ := by
  have nine : ∃ second : Std.Usize, 8#usize + 1#usize = ok second ∧ second = 9#usize := by
    obtain ⟨second, second_is, second_value⟩ := next_index 8#usize 10#usize (by decide)
    exact ⟨second, second_is, by scalar_tac⟩
  obtain ⟨second, second_is, rfl⟩ := nine
  have pair0 {item : Type} (one two : item) : Array.index_usize (Array.make 2#usize [one, two]) 0#usize = ok one :=
    array_read _ _ _ rfl
  have pair1 {item : Type} (one two : item) : Array.index_usize (Array.make 2#usize [one, two]) 1#usize = ok two :=
    array_read _ _ _ rfl
  obtain ⟨n0, _, n0_is, n0_bytes⟩ := node_there nodes 8#usize (by simp)
  obtain ⟨n1, _, n1_is, n1_bytes⟩ := node_there nodes 9#usize (by simp)
  obtain ⟨i0, i0_is, i0_value⟩ := number_there self.leaf_indexes 8#usize (by simp)
  obtain ⟨i1, i1_is, i1_value⟩ := number_there self.leaf_indexes 9#usize (by simp)
  obtain ⟨e0, e0_is, e0_value⟩ := value_of_spec (end_of_ancestor_spec height i0 (by omega))
  obtain ⟨e1, e1_is, e1_value⟩ := value_of_spec (end_of_ancestor_spec height i1 (by omega))
  rw [i0_value] at e0_value
  rw [i1_value] at e1_value
  let tails (place : Nat) : List Nat := tailAt first16 self height.val (8 + place) (nodeOf nodes (8 + place))
  unfold arm_tweakable.Trees.climb_last_two
  simp only [trees_in_groups_is, bind_ok, second_is, pair0, pair1, i0_is, i1_is, e0_is, e1_is, n0_is, n1_is]
  refine WP.spec_bind (Pₘ := fun outputs : Array Arm.Register 2#usize => ∀ (place : Nat) (output : Arm.Register),
    outputs.val[place]? = some output → registerBytes output = tailHash start (tails place)) ?_ ?_
  · by_cases leaf : height = 0#u8
    · have none : height.val = 0 := by rw [leaf]; rfl
      rw [ite_eq_left leaf]
      refine hash_values_spec head start first16 good first_length _ _ tails ?_
      intro place ending value ending_is value_is
      have place_low : place < 2 := by simpa using (List.getElem?_eq_some_iff.mp ending_is).1
      rcases (by omega : place = 0 ∨ place = 1) with rfl | rfl
      · obtain rfl := Option.some.inj ending_is
        obtain rfl := Option.some.inj value_is
        rw [e0_value, n0_bytes]
        simp only [tails, tailAt, hashedAt, none, ↓reduceIte]
        rfl
      · obtain rfl := Option.some.inj ending_is
        obtain rfl := Option.some.inj value_is
        rw [e1_value, n1_bytes]
        simp only [tails, tailAt, hashedAt, none, ↓reduceIte]
        rfl
    · have some_height : 1 ≤ height.val := by
        rcases Nat.eq_zero_or_pos height.val with none | some
        · exact absurd (UScalar.eq_of_val_eq none) leaf
        · exact some
      obtain ⟨_, c0_is, l0, r0, rfl, c0_value⟩ := value_of_spec
        (children_spec self n0 8#usize height (by simp) some_height low)
      obtain ⟨_, c1_is, l1, r1, rfl, c1_value⟩ := value_of_spec
        (children_spec self n1 9#usize height (by simp) some_height low)
      rw [ite_eq_right leaf]
      simp only [c0_is, c1_is, bind_ok]
      refine hash_pairs_spec head start first16 good first_length _ _ tails ?_
      intro place ending left right ending_is pair_is
      have place_low : place < 2 := by simpa using (List.getElem?_eq_some_iff.mp ending_is).1
      rcases (by omega : place = 0 ∨ place = 1) with rfl | rfl
      · obtain rfl := Option.some.inj ending_is
        have same := congrArg (fun pair => pair.val) (Option.some.inj pair_is)
        obtain ⟨rfl, rfl⟩ : l0 = left ∧ r0 = right := by simpa using same
        rw [e0_value, c0_value, n0_bytes]
        rfl
      · obtain rfl := Option.some.inj ending_is
        have same := congrArg (fun pair => pair.val) (Option.some.inj pair_is)
        obtain ⟨rfl, rfl⟩ : l1 = left ∧ r1 = right := by simpa using same
        rw [e1_value, c1_value, n1_bytes]
        rfl
  · intro hashed hashed_are
    obtain ⟨lent, back, lent_is, lent_length, written⟩ := written_after nodes hashed 8#usize rfl
    simp only [lift, lent_is, bind_ok, uncurry_apply_pair, copied lent (Array.to_slice hashed) lent_length (by simp),
      WP.spec_ok]
    intro tree tree_low
    have whole : nodes.val.take 8 ++ hashed.val = nodes.val.take 8 ++ hashed.val ++ nodes.val.drop (8 + 2) := by
      rw [List.drop_eq_nil_of_le (by simp), List.append_nil]
    rw [nodeOf, written, whole, read_back _ _ _ 2 tree (by simp) (by simp) (by omega)]
    by_cases within : 8 ≤ tree ∧ tree < 8 + 2
    · rw [ite_eq_left within, ite_eq_left within]
      have there := List.getElem?_eq_getElem (l := hashed.val) (i := tree - 8) (by simp; omega)
      have value := hashed_are _ _ there
      rw [there, Option.map_some, Option.getD_some]
      have place : 8 + (tree - 8) = tree := by omega
      simpa only [tails, place] using value
    · rw [ite_eq_right within, ite_eq_right within]
      rfl

/-! ## The ten trees, to their roots -/

/-- One height of every tree. -/
theorem every_tree_spec (self : arm_tweakable.Trees) (head : arm_hashes.Head) (start : HashWords) (first16 : List Nat)
    (good : HeadOf start first16 head) (first_length : first16.length = 16) (height : Std.U8) (low : height.val < 14)
    (nodes : Array Arm.Register 10#usize) :
    ∃ groups after, arm_tweakable.ForsKeyFromSignature.run_loop1_loop0 head self.leaf_indexes self.values nodes height 0#usize
        = ok groups ∧ arm_tweakable.Trees.climb_last_two self head height groups = ok after ∧
      ∀ tree, tree < 10 → nodeOf after tree = oneHeight start first16 (numberIn self.leaf_indexes tree)
        (treeValue self.values tree) height.val (nodeOf nodes tree) := by
  have four : arm_hashes.LANES.val = 4 := by simp [arm_hashes.LANES, arm_vectors.WORDS_PER_VECTOR]
  have climb := climb_four_spec self head start first16 good first_length height low
  obtain ⟨nodes1, nodes1_is, nodes1_are⟩ := value_of_spec (climb nodes 0#usize (by decide))
  obtain ⟨nodes2, nodes2_is, nodes2_are⟩ := value_of_spec (climb nodes1 4#usize (by decide))
  obtain ⟨after, after_is, after_are⟩ := value_of_spec
    (climb_last_two_spec self head start first16 good first_length height low nodes2)
  have turn (before next : Array Arm.Register 10#usize) (place placeAfter : Std.Usize) (below : place.val < 8)
      (after_place : placeAfter.val = place.val + 4)
      (is : arm_tweakable.Trees.climb_four self head height before place = ok next) :
      arm_tweakable.ForsKeyFromSignature.run_loop1_loop0.body head self.leaf_indexes self.values height before place
        = ok (ControlFlow.cont (next, placeAfter)) := by
    have inside : place < 8#usize := by scalar_tac
    obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec
      (UScalar.add_spec (x := place) (y := arm_hashes.LANES) (by scalar_tac))
    have same : sum = placeAfter := by scalar_tac
    unfold arm_tweakable.ForsKeyFromSignature.run_loop1_loop0.body
    simp only [trees_in_groups_is, bind_ok, inside, ↓reduceIte, is, sum_is, same]
  refine ⟨nodes2, after, ?_, after_is, fun tree tree_low => ?_⟩
  · unfold arm_tweakable.ForsKeyFromSignature.run_loop1_loop0
    rw [loop_turn _ _ _ (turn nodes nodes1 0#usize 4#usize (by decide) (by decide) nodes1_is),
      loop_turn _ _ _ (turn nodes1 nodes2 4#usize 8#usize (by decide) (by decide) nodes2_is)]
    refine loop_stop _ _ _ ?_
    have past : ¬ 8#usize < 8#usize := by decide
    simp only [arm_tweakable.ForsKeyFromSignature.run_loop1_loop0.body, trees_in_groups_is, bind_ok, past, ↓reduceIte]
  · have one := nodes1_are tree tree_low
    have two := nodes2_are tree tree_low
    have three := after_are tree tree_low
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, show (4#usize : Std.Usize).val = 4 from rfl] at one two
    rw [oneHeight, show first16 ++ (bigEndian 2 height.val ++ bigEndian 4 (numberIn self.leaf_indexes tree / 2 ^ height.val))
      ++ hashedAt (numberIn self.leaf_indexes tree) (treeValue self.values tree) height.val (nodeOf nodes tree)
        = tailAt first16 self height.val tree (nodeOf nodes tree) from rfl]
    rcases (by omega : tree < 4 ∨ (4 ≤ tree ∧ tree < 8) ∨ 8 ≤ tree) with first | second | last
    · rw [three, ite_eq_right (by omega), two, ite_eq_right (by omega), one, ite_eq_left (by omega)]
    · rw [three, ite_eq_right (by omega), two, ite_eq_left (by omega), one, ite_eq_right (by omega)]
    · rw [three, ite_eq_left (by omega), two, ite_eq_right (by omega), one, ite_eq_right (by omega)]

/-- **The public key of a forest**, and its compressions: fourteen for each tree, three for the roots. -/
theorem forest_run_spec (asked : whole_constructions.ForsKeyFromSignature) (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) :
    arm_tweakable.ForsKeyFromSignature.run asked self ⦃ result => result.1.val = 143 ∧
      ∃ output, result.2 = { asked with output } ∧ byteValues output.val
        = keyOfForest start (addressValues asked.nodes_address) (addressValues asked.roots_address)
          (numberIn asked.leaf_indexes) (treeValue asked.trees) ⦄ := by
  have count_is : params.SPHX_FORS_COUNT.val = 10 := by simp [params.SPHX_FORS_COUNT]
  have first_length : ((addressValues asked.nodes_address).take 16).length = 16 := by
    rw [List.length_take, addressValues_length]; rfl
  unfold arm_tweakable.ForsKeyFromSignature.run
  apply WP.spec_bind (head_spec self start start_is asked.nodes_address); intro head good
  obtain ⟨zero, zero_is⟩ : ∃ zero, arm_vectors.zero = ok zero := ⟨_, rfl⟩
  simp only [zero_is, bind_ok]
  refine WP.spec_bind (Pₘ := fun nodes : Array Arm.Register 10#usize => ∀ tree, tree < 10 →
    nodeOf nodes tree = treeValue asked.trees tree 0) ?_ ?_
  · unfold arm_tweakable.ForsKeyFromSignature.run_loop0
    apply WP.spec_mono (every_place_of_array (fun tree _ node => registerBytes node = treeValue asked.trees tree 0)
      _ _ ?turn ?stop)
    case turn =>
      intro current index before inside current_is _
      have below : index < params.SPHX_FORS_COUNT := by scalar_tac
      obtain ⟨next, next_is, next_value⟩ := next_index index params.SPHX_FORS_COUNT (by scalar_tac)
      obtain ⟨values, value, values_is, value_is, value_bytes⟩ := value_there asked.trees index 0#usize
        (by scalar_tac) (by decide)
      obtain ⟨register, register_is, register_bytes⟩ := value_of_spec (load_value_spec value)
      unfold arm_tweakable.ForsKeyFromSignature.run_loop0.body
      simp only [below, ↓reduceIte, values_is, value_is, register_is, bind_ok, array_write _ _ _ _ current_is, next_is,
        WP.spec_ok]
      exact ⟨_, _, rfl, next_value, register_bytes.trans value_bytes⟩
    case stop =>
      intro current index past
      have not_below : ¬ index < params.SPHX_FORS_COUNT := by scalar_tac
      unfold arm_tweakable.ForsKeyFromSignature.run_loop0.body
      simp only [not_below, ↓reduceIte, WP.spec_ok]
    intro nodes nodes_are tree tree_low
    obtain ⟨node, node_is, node_bytes⟩ := nodes_are tree _ (List.getElem?_eq_getElem (by simpa using tree_low))
    rw [nodeOf, node_is, ← node_bytes]
    rfl
  intro leaves leaves_are
  let node (height tree : Nat) : List Nat := grown start ((addressValues asked.nodes_address).take 16)
    (numberIn asked.leaf_indexes tree) (treeValue asked.trees tree) height
  refine WP.spec_bind (Pₘ := fun nodes : Array Arm.Register 10#usize => ∀ tree, tree < 10 →
    nodeOf nodes tree = node 14 tree) ?_ ?_
  · unfold arm_tweakable.ForsKeyFromSignature.run_loop1
    apply loop.spec_decr_nat (fun current => 14 - current.2.val) (fun current => current.2.val ≤ 14 ∧
      ∀ tree, tree < 10 → nodeOf current.1 tree = node current.2.val tree)
    · rintro ⟨nodes, height⟩ ⟨within, done⟩
      dsimp only at within done ⊢
      have height_cast : (core.convert.num.FromUsizeU8.from height).val = height.val := by simp
      unfold arm_tweakable.ForsKeyFromSignature.run_loop1.body
      by_cases low : height.val < 14
      · have below : core.convert.num.FromUsizeU8.from height < 14#usize := by scalar_tac
        obtain ⟨groups, after, groups_is, after_is, after_are⟩ := every_tree_spec ⟨asked.leaf_indexes, asked.trees⟩ head
          start _ good first_length height low nodes
        dsimp only at groups_is
        simp only [lift, tree_values_is, bind_ok, below, ↓reduceIte, groups_is, after_is]
        step as ⟨ next, next_is ⟩
        refine ⟨by scalar_tac, fun tree tree_low => ?_, by scalar_tac⟩
        rw [after_are tree tree_low, done tree tree_low, show next.val = height.val + 1 by scalar_tac]
        rfl
      · have not_below : ¬ core.convert.num.FromUsizeU8.from height < 14#usize := by scalar_tac
        simp only [lift, tree_values_is, bind_ok, not_below, ↓reduceIte, WP.spec_ok]
        rw [show 14 = height.val by omega]
        exact done
    · exact ⟨by simp, leaves_are⟩
  intro roots roots_are
  simp only [lift, bind_ok]
  apply WP.spec_bind (compress_values_spec self start start_is asked.roots_address (Array.to_slice roots) (by simp))
  rintro _ ⟨output, rfl, output_is⟩
  obtain ⟨stored, stored_is, stored_value⟩ := value_of_spec (store_value_spec output)
  obtain ⟨blocks, blocks_is, blocks_value⟩ := value_of_spec (blocks_of_values_spec params.SPHX_FORS_COUNT (by omega))
  rw [count_is] at blocks_value
  simp only [one_read, bind_ok, stored_is, tree_values_is, blocks_is]
  step as ⟨ hashes, hashes_are ⟩
  step as ⟨ total, total_is ⟩
  refine ⟨by rw [total_is, hashes_are, blocks_value, count_is], stored, rfl, ?_⟩
  have size : (Array.to_slice roots).length = 10 := by simp
  have same (tree : Nat) : ArmWalk.registersAt (Array.to_slice roots) tree = nodeOf roots tree := by
    simp only [ArmWalk.registersAt, nodeOf, Array.to_slice, Slice.from_val]
  rw [stored_value, output_is, keyOfForest, ArmKeys.registers_in_order (Array.to_slice roots) (node 14) (fun tree tree_low =>
    (same tree).trans (roots_are tree (size ▸ tree_low))), size]

/-- **The key of a forest, asked of the engine.** When the signature does not hold ten trees, nothing is asked. -/
theorem whole_fors_key_gives (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (leafIndexes : Array Std.U32 10#usize) (keyPair : wots.WotsTwKeyPair) :
    whole_constructions.TweakableHash.whole_fors_key_from_signature hashes signature leafIndexes keyPair
      = ok (none, hashes) ∨
    ∃ (trees : Array (Array (Array Std.U8 16#usize) 14#usize) 10#usize) (key : Array Std.U8 16#usize)
      (after : tweakable.TweakableHash),
      trees.val = (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).val ∧
      whole_constructions.TweakableHash.whole_fors_key_from_signature hashes signature leafIndexes keyPair
        = ok (some key, after) ∧
      after.seeded_state = hashes.seeded_state ∧ Counted hashes.hashing after.hashing 143 ∧
      byteValues key.val = keyOfForest (hashWordsOf hashes.seeded_state)
        (forsTreeAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val 0 0)
        (forsRootsAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val)
        (numberIn leafIndexes) (treeValue trees) := by
  obtain ⟨nodesAddress, nodesAddress_is, nodesAddress_value⟩ := value_of_spec
    (fors_tree_spec keyPair.tree keyPair.keypair_index { height := 0#u32, index := 0#u32 })
  obtain ⟨rootsAddress, rootsAddress_is, rootsAddress_value⟩ := value_of_spec
    (fors_roots_spec keyPair.tree keyPair.keypair_index)
  unfold whole_constructions.TweakableHash.whole_fors_key_from_signature
  simp only [as_chunks_is 16#usize signature.bytes (by simp),
    as_chunks_is 14#usize (wholeChunks 16#usize signature.bytes) (by simp), nodesAddress_is, rootsAddress_is, bind_ok,
    uncurry_apply_pair, core.array.TryFromSharedArraySlice.try_from]
  by_cases ten : (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).len = 10#usize
  · simp only [ten, ↓reduceDIte, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    set trees : Array (Array (Array Std.U8 16#usize) 14#usize) 10#usize :=
      Array.from (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).val _ with trees_are
    obtain ⟨start, start_is, start_hash⟩ := value_of_spec (start_load_spec hashes.seeded_state)
    let asked : whole_constructions.ForsKeyFromSignature :=
      { nodes_address := nodesAddress, roots_address := rootsAddress, leaf_indexes := leafIndexes, trees,
        output := Array.repeat 16#usize 0#u8 }
    obtain ⟨⟨compressions, built⟩, run_is, count_is, key, built_is, key_is⟩ :=
      value_of_spec (forest_run_spec asked start _ start_hash)
    dsimp only at built_is count_is key_is
    subst built_is
    have given := constructs_gives hashes (whole_constructions.Construction.ForsKeyFromSignature asked)
      (whole_constructions.Construction.ForsKeyFromSignature { asked with output := key }) compressions (by
        unfold arm_tweakable.run
        simp only [start_is, bind_ok, run_is, uncurry_apply_pair])
    rcases given with nothing | ⟨after, done, same_state, counted⟩
    · left
      simp only [asked] at nothing
      simp only [nothing, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
      rfl
    · right
      rw [count_is] at counted
      refine ⟨trees, key, after, by simp [trees_are], ?_, same_state, counted, ?_⟩
      · simp only [asked] at done
        simp only [done, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
        rfl
      · rw [key_is, nodesAddress_value, rootsAddress_value]
        rfl
  · left
    simp only [ten, ↓reduceDIte, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end ShrincsProofs.Rust.ArmFors
