/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The climb of one tree in registers (`Climb` of `src/arm_tweakable.rs`), as Aeneas translated it: a node never leaves the
registers between two levels.
-/
import ShrincsProofs.Rust.ArmNodes
import ShrincsProofs.Rust.HashValues
import ShrincsProofs.Rust.WholeTrees

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmHashes
open ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.ArmMessages ShrincsProofs.Rust.ArmNodes
open ShrincsProofs.Rust.Tails ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.Chains ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.WholeTrees

namespace ShrincsProofs.Rust.ArmClimb

open bitcoin2050_shrincs

/-- All the bits of the last one of an index, from nothing less it. -/
theorem mask_of_index (index : Std.U32) :
    (core.num.U32.wrapping_sub 0#u32 (index &&& 1#u32)).bv = if index.val % 2 = 0 then 0 else BitVec.allOnes 32 := by
  have bit_is : (index &&& 1#u32).val = index.val % 2 := by simp [Nat.and_one_is_mod]
  by_cases is_even : index.val % 2 = 0
  · have none : index &&& 1#u32 = 0#u32 := UScalar.eq_of_val_eq (by rw [bit_is, is_even]; rfl)
    rw [ite_eq_left is_even, none]
    rfl
  · have one : index &&& 1#u32 = 1#u32 := UScalar.eq_of_val_eq (by rw [bit_is, show index.val % 2 = 1 by omega]; rfl)
    rw [ite_eq_right is_even, one]
    rfl

theorem dupWord_all : Arm.dupWord (BitVec.allOnes 32) = BitVec.allOnes 128 := by decide +kernel
theorem dupWord_none : Arm.dupWord 0 = 0 := by decide +kernel

theorem bsl_none (ones zeros : Arm.Register) : Arm.bsl 0 ones zeros = zeros := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit _
  simp [Arm.bsl]

theorem bsl_all (ones zeros : Arm.Register) : Arm.bsl (BitVec.allOnes 128) ones zeros = ones := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [Arm.bsl, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, inside, decide_true, Bool.and_true]
  cases ones.getLsbD bit <;> cases zeros.getLsbD bit <;> rfl

/-- **The left child first**: a node of an even index is the left one. -/
theorem ordered_spec (node sibling : Arm.Register) (nodeIndex : Std.U32) :
    arm_vectors.ordered node sibling nodeIndex ⦃ pair => ∃ left right, pair = Array.make 2#usize [left, right] ∧
      registerBytes left ++ registerBytes right
        = orderedChildren nodeIndex.val (registerBytes node) (registerBytes sibling) ⦄ := by
  unfold arm_vectors.ordered arm_vectors.repeated
  simp only [lift, bind_ok, core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
    core.core_arch.arm_shared.neon.generated.vbslq_u32, WP.spec_ok, mask_of_index, orderedChildren]
  by_cases is_even : nodeIndex.val % 2 = 0
  · simp only [is_even, ↓reduceIte, dupWord_none, bsl_none]
    exact ⟨node, sibling, rfl, rfl⟩
  · simp only [is_even, ↓reduceIte, dupWord_all, bsl_all]
    exact ⟨sibling, node, rfl, rfl⟩

/-- The last six bytes of the address of an ancestor: the low half of its height, then its index. -/
theorem end_of_ancestor_spec (height : Std.U8) (leafIndex : Std.U32) (low : height.val < 32) :
    arm_tweakable.end_of_ancestor height leafIndex ⦃ halves =>
      (halfBytes halves).drop 10 = bigEndian 2 height.val ++ bigEndian 4 (leafIndex.val / 2 ^ height.val) ⦄ := by
  have sixteen : arm_tweakable.HIGH_HALF.val = 16 := by simp [arm_tweakable.HIGH_HALF]
  have leaf_small : leafIndex.val < 2 ^ 32 := leafIndex.bv.isLt
  unfold arm_tweakable.end_of_ancestor
  step as ⟨ index, index_is ⟩
  simp only [lift, bind_ok]
  step as ⟨ highHeight, highHeight_is ⟩
  step as ⟨ highIndex, highIndex_is ⟩
  step as ⟨ word4, word4_is ⟩
  step as ⟨ lowIndex, lowIndex_is ⟩
  have height_cast : (core.convert.num.FromU32U8.from height).val = height.val := by simp
  have size : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [height_cast, sixteen, Nat.shiftLeft_eq, size, Nat.mod_eq_of_lt (by omega)] at highHeight_is
  rw [sixteen, Nat.shiftRight_eq_div_pow] at highIndex_is
  rw [sixteen, Nat.shiftLeft_eq, size] at lowIndex_is
  have index_small : index.val < 2 ^ 32 := index.bv.isLt
  have low_part : lowIndex.val / 2 ^ 16 = index.val % 2 ^ 16 := by omega
  apply WP.spec_mono (last_three_halves_spec word4 lowIndex)
  intro halves halves_are
  rw [halves_are, word4_is, highHeight_is, highIndex_is, low_part, bigEndian_halves _ _ (by omega) (by omega),
    List.append_assoc, ← bigEndian_halves _ _ (by omega) (by omega), ← Nat.shiftRight_eq_div_pow _ height.val, ← index_is]
  congr 2
  omega

/-- **The climb in registers**, from the first node to the top of its path. -/
theorem climb_run_spec (self : whole_constructions.Climb) (begin : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf begin.abcd begin.efgh = start) (low : self.path.length < 32) :
    arm_tweakable.Climb.run self begin ⦃ result => ∃ node, result = (Slice.len self.path, { self with node }) ∧
      byteValues node.val = climbedNode start ((addressValues self.nodes_address).take 16) self.leaf_index.val self.path
        (byteValues self.node.val) self.path.length ⦄ := by
  have first_length : ((addressValues self.nodes_address).take 16).length = 16 := by
    rw [List.length_take, addressValues_length]; rfl
  unfold arm_tweakable.Climb.run arm_tweakable.Climb.run_loop
  apply WP.spec_bind (head_spec begin start start_is self.nodes_address)
  intro head good
  apply WP.spec_bind (load_value_spec self.node)
  intro leaf leaf_is
  set first := (addressValues self.nodes_address).take 16
  apply WP.spec_bind (Pₘ := fun node : Arm.Register => registerBytes node
    = climbedNode start first self.leaf_index.val self.path (byteValues self.node.val) self.path.length)
  · apply loop.spec_decr_nat (fun current => self.path.length - current.2.2.val)
      (fun current : Arm.Register × Std.U8 × Std.Usize => current.2.2.val ≤ self.path.length ∧
        current.2.1.val = current.2.2.val ∧ registerBytes current.1
          = climbedNode start first self.leaf_index.val self.path (byteValues self.node.val) current.2.2.val)
    case hInv => exact ⟨by simp, by simp, by simp [climbedNode, leaf_is]⟩
    rintro ⟨node, height, level⟩ ⟨level_low, height_is, node_is⟩
    dsimp only at level_low height_is node_is ⊢
    unfold arm_tweakable.Climb.run_loop.body
    have path_length : (Slice.len self.path).val = self.path.length := by simp
    by_cases inside : level.val < self.path.length
    · have below : level < Slice.len self.path := by scalar_tac
      have sibling_is := List.getElem?_eq_getElem (l := self.path.val) (i := level.val) inside
      simp only [below, ↓reduceIte, slice_read _ _ _ sibling_is, bind_ok]
      apply WP.spec_bind (load_value_spec _)
      intro sibling sibling_bytes
      step as ⟨ nodeIndex, nodeIndex_is ⟩
      apply WP.spec_bind (ordered_spec node sibling nodeIndex)
      rintro _ ⟨left, right, rfl, children_are⟩
      step as ⟨ parentHeight, parentHeight_is ⟩
      apply WP.spec_bind (end_of_ancestor_spec parentHeight self.leaf_index (by omega))
      intro ending ending_is
      apply WP.spec_bind (hash_pairs_spec head start first good first_length (Array.make 1#usize [ending])
        (Array.make 1#usize [Array.make 2#usize [left, right]])
        (fun _ => first ++ (halfBytes ending).drop 10 ++ (registerBytes left ++ registerBytes right)) ?tails)
      case tails =>
        intro place other otherLeft otherRight other_is pair_is
        have at_zero : place = 0 := by
          have := (List.getElem?_eq_some_iff.mp other_is).1
          simpa using this
        subst at_zero
        cases other_is
        have same := congrArg (fun values : Array Arm.Register 2#usize => values.val) (Option.some.inj pair_is)
        simp only [Array.make_val, List.cons.injEq, and_true] at same
        rw [same.1, same.2]
      intro outputs outputs_are
      obtain ⟨output, outputs_made⟩ : ∃ output, outputs.val = [output] := List.length_eq_one_iff.mp (by simp)
      have output_is := outputs_are 0 output (by rw [outputs_made]; rfl)
      simp only [array_read outputs 0#usize output (by rw [outputs_made]; rfl), bind_ok]
      step as ⟨ nextLevel, nextLevel_is ⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have sibling_value : valueOf self.path level.val = registerBytes sibling := by
        rw [sibling_bytes, valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, sibling_is]; rfl
      rw [nextLevel_is, climbedNode_next, ← node_is, sibling_value, output_is, ending_is, parentHeight_is, height_is,
        children_are, nodeIndex_is, height_is, Nat.shiftRight_eq_div_pow]
    · have not_below : ¬ level < Slice.len self.path := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      rw [node_is, show level.val = self.path.length by omega]
  intro node node_is
  apply WP.spec_bind (store_value_spec node)
  intro value value_is
  simp only [WP.spec_ok]
  exact ⟨value, rfl, value_is.trans node_is⟩

end ShrincsProofs.Rust.ArmClimb
