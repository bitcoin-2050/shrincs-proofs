/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from one state, each hashed into the output at its place: what an engine that takes several blocks at once has
to keep, whatever its instructions.
-/
import ShrincsProofs.Rust.Chunks
import ShrincsProofs.Rust.PortableEngine

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Loops ShrincsProofs.Rust.TweakableHashes

namespace ShrincsProofs.Rust.HashedBlocks

/-- The output of a block, from the state `start`. -/
def HashedFrom (start : HashWords) (block : Array Std.U8 64#usize) (output : Array Std.U8 16#usize) : Prop :=
  outputValues output = hashFrom start block

theorem firstHashed_of_related (start : HashWords) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (related : List.Forall₂ (HashedFrom start) blocks.val outputs.val) :
    FirstHashed start blocks outputs blocks.length := by
  refine ⟨related.length_eq.symm, le_refl _, fun index inside => ?_⟩
  have block_is : blocks.val[index]? = some (blocks.val[index]'inside) := List.getElem?_eq_getElem inside
  obtain ⟨output, output_is, output_value⟩ := place_of_related related index _ block_is
  rw [output_is, block_is, Option.map_some, Option.map_some, output_value]

end ShrincsProofs.Rust.HashedBlocks
