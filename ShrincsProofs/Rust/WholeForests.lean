/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key of a FORS signature that an engine computes whole, said for every state that the hashes start from: the
value to compute, apart from the instructions that compute it.
-/
import ShrincsProofs.Rust.WholeKeys
import ShrincsProofs.Spec.Stateless

open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Tails ShrincsProofs.Rust.WholeKeys

namespace ShrincsProofs.Rust.WholeForests

/-- What is hashed at a height: the value revealed at the height 0, and above it the node reached and its sibling, in
their order. -/
def hashedAt (leafIndex : Nat) (values : Nat → List Nat) (height : Nat) (node : List Nat) : List Nat :=
  if height = 0 then node else orderedChildren (leafIndex / 2 ^ (height - 1)) node (values height)

/-- One more height of a tree: the address ends with the height and the index of the node. -/
def oneHeight (start : HashWords) (first : List Nat) (leafIndex : Nat) (values : Nat → List Nat) (height : Nat)
    (node : List Nat) : List Nat :=
  tailHash start (first ++ (bigEndian 2 height ++ bigEndian 4 (leafIndex / 2 ^ height))
    ++ hashedAt leafIndex values height node)

/-- A tree after `heights` hashes: first the value revealed, then its leaf, then each parent. -/
def grown (start : HashWords) (first : List Nat) (leafIndex : Nat) (values : Nat → List Nat) : Nat → List Nat
  | 0 => values 0
  | heights + 1 => oneHeight start first leafIndex values heights (grown start first leafIndex values heights)

/-- The public key of a forest of ten trees of thirteen levels: the roots, hashed together. -/
def keyOfForest (start : HashWords) (nodesAddress rootsAddress : List Nat) (leafIndexes : Nat → Nat)
    (values : Nat → Nat → List Nat) : List Nat :=
  messageHash start (rootsAddress ++ (List.range 10).flatMap fun tree =>
    grown start (nodesAddress.take 16) (leafIndexes tree) (values tree) 14)

/-- A tree depends only on the values of the heights it has passed, and on the one revealed. -/
theorem grown_same (start : HashWords) (first : List Nat) (leafIndex : Nat) (values otherValues : Nat → List Nat)
    (heights : Nat) (same : ∀ height, height < heights ∨ height = 0 → values height = otherValues height) :
    grown start first leafIndex values heights = grown start first leafIndex otherValues heights := by
  induction heights with
  | zero => exact same 0 (Or.inr rfl)
  | succ heights induction_hypothesis =>
    rw [grown, grown, induction_hypothesis fun height low => same height (by omega), oneHeight, oneHeight, hashedAt,
      hashedAt, same heights (by omega)]

/-- Only the index and the fourteen values of each of the ten trees count. -/
theorem keyOfForest_same (start : HashWords) (nodesAddress rootsAddress : List Nat) (leafIndexes : Nat → Nat)
    (values otherValues : Nat → Nat → List Nat)
    (same : ∀ tree height, tree < 10 → height < 14 → values tree height = otherValues tree height) :
    keyOfForest start nodesAddress rootsAddress leafIndexes values
      = keyOfForest start nodesAddress rootsAddress leafIndexes otherValues := by
  rw [keyOfForest, keyOfForest]
  refine congrArg (fun roots => messageHash start (rootsAddress ++ roots)) (List.flatMap_congr fun tree member => ?_)
  exact grown_same start _ _ _ _ 14 fun height low => same tree height (List.mem_range.mp member) (by omega)

end ShrincsProofs.Rust.WholeForests
