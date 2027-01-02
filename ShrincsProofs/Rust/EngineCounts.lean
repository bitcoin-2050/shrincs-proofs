/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the engine of the crate adds to its counter (`src/engine.rs`), as Aeneas translated it: one for each block of 64
bytes that it compresses. Above this file, nothing of the count looks inside the engine: for another engine, the four
theorems below are to be proved again, and nothing else. The folder `engines` has this file for each other build.
-/
import ShrincsProofs.Rust.PortableEngineCounts

open Aeneas Aeneas.Std Result
open ShrincsProofs.Rust.Returned

namespace ShrincsProofs.Rust.EngineCounts

open bitcoin2050_shrincs

/-- **`compress_block` counts one block.** -/
theorem compress_block_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {block : Array Std.U8 64#usize} {answer : engine.HashEngine × Array Std.U32 8#usize}
    (returned : engine.HashEngine.compress_block hashing state block = ok answer) : Counted hashing answer.1 1 := by
  unfold engine.HashEngine.compress_block at returned
  obtain ⟨counting, counting_is, returned⟩ := first_part returned
  obtain ⟨next, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  rw [← returned]
  exact count_counted counting_is

/-- **`hash_block_from_state` counts one block.** -/
theorem hash_block_from_state_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {block : Array Std.U8 64#usize} {answer : Array Std.U8 16#usize × engine.HashEngine}
    (returned : engine.HashEngine.hash_block_from_state hashing state block = ok answer) :
    Counted hashing answer.2 1 := by
  unfold engine.HashEngine.hash_block_from_state at returned
  obtain ⟨counting, counting_is, returned⟩ := first_part returned
  obtain ⟨next, _, returned⟩ := first_part returned
  obtain ⟨output, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  rw [← returned]
  exact count_counted counting_is

/-- **`hash_from_state` counts the blocks it is given.** -/
theorem hash_from_state_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : engine.HashEngine × Slice (Array Std.U8 16#usize)}
    (returned : engine.HashEngine.hash_from_state hashing state blocks outputs = ok answer) :
    Counted hashing answer.1 blocks.length := by
  unfold engine.HashEngine.hash_from_state at returned
  exact hash_from_state_portable_counted returned

/-- **`compress_whole_blocks` counts the whole blocks of its bytes.** -/
theorem compress_whole_blocks_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {data : Slice Std.U8} {position : Std.Usize} (inside : position.val ≤ data.length)
    {answer : Std.Usize × engine.HashEngine × Array Std.U32 8#usize}
    (returned : engine.HashEngine.compress_whole_blocks hashing state data position = ok answer) :
    Counted hashing answer.2.1 ((data.length - position.val) / 64) := by
  unfold engine.HashEngine.compress_whole_blocks at returned
  exact compress_whole_blocks_portable_counted inside returned

end ShrincsProofs.Rust.EngineCounts
