/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the crate gets when it asks its engine for a whole construction (`src/whole_constructions.rs`), as Aeneas translated
it: nothing from the portable engine, and from the SHA-2 instructions the value and the number of compressions.
-/
import ShrincsProofs.Rust.ArmClimb
import ShrincsProofs.Rust.EngineCounts

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.ArmClimb ShrincsProofs.Rust.WholeTrees
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.EngineCounts

namespace ShrincsProofs.Rust.ArmWhole

open bitcoin2050_shrincs

/-- **The engine asked for a construction**: the portable one does nothing, and says so; the instructions do it, and their
compressions are counted. -/
theorem constructs_gives (hashes : tweakable.TweakableHash) (asked built : whole_constructions.Construction)
    (compressions : Std.Usize)
    (run_is : arm_tweakable.run hashes.seeded_state (whole_work.Work.Construction asked)
      = ok (compressions, whole_work.Work.Construction built)) :
    whole_constructions.TweakableHash.constructs hashes asked = ok (false, hashes, asked) ∨
    ∃ after, whole_constructions.TweakableHash.constructs hashes asked = ok (true, after, built) ∧
      after.seeded_state = hashes.seeded_state ∧ Counted hashes.hashing after.hashing compressions.val := by
  obtain ⟨⟨engine, count⟩, state⟩ := hashes
  obtain ⟨kind⟩ := engine
  unfold whole_constructions.TweakableHash.constructs tweakable.TweakableHash.does_whole engine.HashEngine.does_whole
  cases kind with
  | Portable =>
    left
    simp only [bind_ok, uncurry_apply_pair]
  | Instructions instructions =>
    right
    dsimp only at run_is
    simp only [sha256_arm_lanes.ArmSha2Lanes.run_whole, run_is, bind_ok, uncurry_apply_pair, engine.HashEngine.count, lift]
    refine ⟨_, rfl, rfl, ?_⟩
    exact count_counted (by simp only [engine.HashEngine.count, lift, bind_ok])

/-- **The climb of a tree, asked of the engine.** -/
theorem whole_climb_gives (hashes : tweakable.TweakableHash) (nodesAddress : address.Address) (leafIndex : Std.U32)
    (leaf : Array Std.U8 16#usize) (path : Slice (Array Std.U8 16#usize)) (low : path.length < 32) :
    whole_constructions.TweakableHash.whole_climb hashes nodesAddress leafIndex leaf path = ok (none, hashes) ∨
    ∃ root after, whole_constructions.TweakableHash.whole_climb hashes nodesAddress leafIndex leaf path
        = ok (some root, after) ∧ after.seeded_state = hashes.seeded_state ∧
      Counted hashes.hashing after.hashing path.length ∧
      byteValues root.val = climbedNode (hashWordsOf hashes.seeded_state) ((addressValues nodesAddress).take 16)
        leafIndex.val path (byteValues leaf.val) path.length := by
  obtain ⟨start, start_is, start_hash⟩ := value_of_spec (start_load_spec hashes.seeded_state)
  obtain ⟨_, climbed, root, rfl, root_is⟩ := value_of_spec (climb_run_spec
    { nodes_address := nodesAddress, leaf_index := leafIndex, path, node := leaf } start _ start_hash low)
  have given := constructs_gives hashes
    (whole_constructions.Construction.Climb { nodes_address := nodesAddress, leaf_index := leafIndex, path, node := leaf })
    (whole_constructions.Construction.Climb { nodes_address := nodesAddress, leaf_index := leafIndex, path, node := root })
    (Slice.len path) (by
      unfold arm_tweakable.run
      simp only [start_is, bind_ok, climbed, uncurry_apply_pair])
  unfold whole_constructions.TweakableHash.whole_climb
  rcases given with nothing | ⟨after, done, same_state, counted⟩
  · left
    simp only [nothing, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
    rfl
  · right
    refine ⟨root, after, ?_, same_state, by simpa using counted, root_is⟩
    simp only [done, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
    rfl

end ShrincsProofs.Rust.ArmWhole
