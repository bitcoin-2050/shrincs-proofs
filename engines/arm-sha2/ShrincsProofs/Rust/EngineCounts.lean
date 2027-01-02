/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the engine of the crate adds to its counter (`src/engine.rs`) in the build for 64-bit Arm processors with the
feature `arm-sha2`, as Aeneas translated it: one for each block of 64 bytes that it compresses, on the portable engine and
on the SHA-2 instructions.
-/
import ShrincsProofs.Rust.PortableEngineCounts
import ShrincsProofs.Rust.Chunks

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
  have counted : Counted hashing counting 1 := count_counted counting_is
  split at returned
  · obtain ⟨next, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    rwa [← returned]
  · simp only [core.array.from_ref, core.slice.raw.from_ref, core.array.from_mut, bind_ok, uncurry_apply_pair] at returned
    obtain ⟨next, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    rwa [← returned]

/-- **`hash_block_from_state` counts one block.** -/
theorem hash_block_from_state_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {block : Array Std.U8 64#usize} {answer : Array Std.U8 16#usize × engine.HashEngine}
    (returned : engine.HashEngine.hash_block_from_state hashing state block = ok answer) :
    Counted hashing answer.2 1 := by
  unfold engine.HashEngine.hash_block_from_state at returned
  obtain ⟨counting, counting_is, returned⟩ := first_part returned
  have counted : Counted hashing counting 1 := count_counted counting_is
  split at returned
  · obtain ⟨next, _, returned⟩ := first_part returned
    obtain ⟨output, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    rwa [← returned]
  · obtain ⟨blocks, _, returned⟩ := first_part returned
    obtain ⟨⟨outputs, giveBack⟩, _, returned⟩ := first_part returned
    obtain ⟨⟨told, done⟩, _, returned⟩ := first_part returned
    simp only [uncurry_apply_pair, Result.ok.injEq] at returned
    rwa [← returned]

/-- The instructions tell that they did the whole work, one compression for each block. -/
theorem run_whole_tells {instructions : sha256_arm_lanes.ArmSha2Lanes} {start : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : Option Std.Usize × whole_work.Work}
    (returned : sha256_arm_lanes.ArmSha2Lanes.run_whole instructions start (whole_work.Work.Blocks { blocks, outputs })
      = ok answer) :
    ∃ hashed, answer = (some (Slice.len blocks), whole_work.Work.Blocks { blocks, outputs := hashed }) := by
  unfold sha256_arm_lanes.ArmSha2Lanes.run_whole arm_tweakable.run arm_tweakable.Blocks.run at returned
  obtain ⟨⟨count, work⟩, run_is, returned⟩ := first_part returned
  obtain ⟨self, _, run_is⟩ := first_part run_is
  obtain ⟨⟨blocks_count, done⟩, done_is, run_is⟩ := first_part run_is
  obtain ⟨hashed, _, done_is⟩ := first_part done_is
  simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at done_is run_is returned
  obtain ⟨rfl, rfl⟩ := done_is
  obtain ⟨rfl, rfl⟩ := run_is
  exact ⟨hashed, returned.symm⟩

/-- **`hash_from_state` counts the blocks it is given.** -/
theorem hash_from_state_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : engine.HashEngine × Slice (Array Std.U8 16#usize)}
    (returned : engine.HashEngine.hash_from_state hashing state blocks outputs = ok answer) :
    Counted hashing answer.1 blocks.length := by
  unfold engine.HashEngine.hash_from_state at returned
  split at returned
  · have counted := hash_from_state_portable_counted returned
    exact counted
  · rename_i instructions kind_is
    unfold engine.HashEngine.does_whole at returned
    simp only [kind_is] at returned
    obtain ⟨⟨whole, after, work⟩, done_is, returned⟩ := first_part returned
    obtain ⟨⟨told, work_done⟩, run_is, done_is⟩ := first_part done_is
    obtain ⟨hashed, told_is⟩ := run_whole_tells run_is
    cases told_is
    simp only [uncurry_apply_pair] at done_is
    obtain ⟨counting, counting_is, done_is⟩ := first_part done_is
    simp only [Result.ok.injEq, Prod.mk.injEq] at done_is
    obtain ⟨_, rfl, rfl⟩ := done_is
    simp only [uncurry_apply_pair, Result.ok.injEq] at returned
    rw [← returned]
    simpa [Counted] using count_counted counting_is

/-- **`compress_whole_blocks` counts the whole blocks of its bytes.** -/
theorem compress_whole_blocks_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {data : Slice Std.U8} {position : Std.Usize} (inside : position.val ≤ data.length)
    {answer : Std.Usize × engine.HashEngine × Array Std.U32 8#usize}
    (returned : engine.HashEngine.compress_whole_blocks hashing state data position = ok answer) :
    Counted hashing answer.2.1 ((data.length - position.val) / 64) := by
  unfold engine.HashEngine.compress_whole_blocks at returned
  split at returned
  · have counted := compress_whole_blocks_portable_counted inside returned
    exact counted
  · obtain ⟨⟨before, remaining⟩, split_is, returned⟩ := first_part returned
    obtain ⟨_, remaining_length, _⟩ := kept (core.slice.Slice.split_at.spec data position (by scalar_tac)) split_is
    simp only [uncurry_apply_pair, Chunks.as_chunks_is 64#usize remaining (by simp),
      Chunks.as_chunks_is 1#usize (wholeChunks 64#usize remaining) (by simp), bind_ok,
      core.array.from_mut] at returned
    obtain ⟨counting, counting_is, returned⟩ := first_part returned
    obtain ⟨after, _, returned⟩ := first_part returned
    obtain ⟨absorbed, _, returned⟩ := first_part returned
    obtain ⟨next, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    have blocks_are : (Slice.len (wholeChunks 64#usize remaining)).val = (data.length - position.val) / 64 := by
      rw [Slice.len_val, Slice.length, Chunks.wholeChunks_length]
      have : remaining.val.length = data.length - position.val := remaining_length
      rw [this]; simp
    rw [← returned, ← blocks_are]
    simpa [Counted] using count_counted counting_is

end ShrincsProofs.Rust.EngineCounts
