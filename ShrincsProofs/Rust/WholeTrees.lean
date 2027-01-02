/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The climbs of trees that an engine does whole, said for every state that the hashes start from: the value to compute, apart
from the instructions that compute it.
-/
import ShrincsProofs.Rust.Chains
import ShrincsProofs.Rust.Tails
import ShrincsProofs.Spec.Stateless

open Aeneas Aeneas.Std
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Chains ShrincsProofs.Rust.Tails

namespace ShrincsProofs.Rust.WholeTrees

/-- The address of a node of a tree: the first sixteen bytes of any address of this tree, then the height and the index. -/
theorem node_address (height index addressType keypairIndex level node : Nat) (small : level < 65536) :
    (packAddress height index addressType keypairIndex 0 0).take 16 ++ (bigEndian 2 level ++ bigEndian 4 node)
      = packAddress height index addressType keypairIndex level node := by
  have level_is : bigEndian 4 level = [0, 0] ++ bigEndian 2 level := by
    have first : level / 16777216 % 256 = 0 := by omega
    have second : level / 65536 % 256 = 0 := by omega
    simp [bigEndian, List.range_succ, first, second]
  have head : packAddress height index addressType keypairIndex 0 0
      = (bigEndian 1 height ++ bigEndian 8 index ++ bigEndian 1 addressType ++ bigEndian 4 keypairIndex ++ [0, 0])
        ++ ([0, 0] ++ bigEndian 4 0) := by
    simp [packAddress, bigEndian, List.range_succ]
  rw [head, List.take_left' (by simp [bigEndian_length]), packAddress, level_is]
  simp only [List.append_assoc]

/-- The climb of a tree from a state: at each level the address ends with the height and the index of the parent. -/
def climbedNode (start : HashWords) (first : List Nat) (leafIndex : Nat) (path : Slice (Array Std.U8 16#usize))
    (leaf : List Nat) (levels : Nat) : List Nat :=
  (List.range levels).foldl (fun node level =>
    tailHash start (first ++ (bigEndian 2 (level + 1) ++ bigEndian 4 (leafIndex / 2 ^ (level + 1)))
      ++ orderedChildren (leafIndex / 2 ^ level) node (valueOf path level))) leaf

theorem climbedNode_next (start : HashWords) (first : List Nat) (leafIndex : Nat) (path : Slice (Array Std.U8 16#usize))
    (leaf : List Nat) (level : Nat) :
    climbedNode start first leafIndex path leaf (level + 1)
      = tailHash start (first ++ (bigEndian 2 (level + 1) ++ bigEndian 4 (leafIndex / 2 ^ (level + 1)))
          ++ orderedChildren (leafIndex / 2 ^ level) (climbedNode start first leafIndex path leaf level)
            (valueOf path level)) := by
  rw [climbedNode, List.range_succ, List.foldl_concat]
  rfl

end ShrincsProofs.Rust.WholeTrees
