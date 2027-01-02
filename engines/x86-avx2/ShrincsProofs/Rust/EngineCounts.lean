/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the engine of the crate adds to its counter (`src/engine.rs`) in the build with the feature `x86-avx2`, as Aeneas
translated it: one for each block of 64 bytes that it compresses, on the portable engine, on the SHA instructions of
x86-64, and in AVX2 registers.
-/
import ShrincsProofs.Rust.PortableEngineCounts
import ShrincsProofs.Rust.X86Lanes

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
  · simp only [core.array.from_ref, core.slice.raw.from_ref, core.array.from_mut, bind_ok, uncurry_apply_pair]
      at returned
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

/-- The SHA instructions tell that they did the whole work, one compression for each block. -/
theorem run_whole_sha_tells {instructions : sha256_x86_lanes.X86ShaNiLanes} {start : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : Option Std.Usize × whole_work.Work}
    (returned : sha256_x86_lanes.X86ShaNiLanes.run_whole instructions start (whole_work.Work.Blocks { blocks, outputs })
      = ok answer) : answer.1 = some (Slice.len blocks) := by
  unfold sha256_x86_lanes.X86ShaNiLanes.run_whole at returned
  obtain ⟨hashed, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  rw [← returned]

/-- The AVX2 code tells one compression for each block, and gives blocks back. -/
theorem avx2_blocks_tell {from_ : avx2_hashes.Start} {start : Array Std.U32 8#usize} {work : whole_work.Blocks}
    {answer : Std.Usize × whole_work.Blocks} (returned : avx2_tweakable.Blocks.run work from_ start = ok answer) :
    answer.1 = Slice.len work.blocks := by
  unfold avx2_tweakable.Blocks.run at returned
  dsimp only at returned
  split at returned
  · rename_i one
    split at returned
    · obtain ⟨_, _, returned⟩ := first_part returned
      obtain ⟨_, _, returned⟩ := first_part returned
      obtain ⟨_, _, returned⟩ := first_part returned
      obtain ⟨⟨_, _⟩, _, returned⟩ := first_part returned
      simp only [uncurry_apply_pair] at returned
      obtain ⟨_, _, returned⟩ := first_part returned
      rw [Result.ok.injEq] at returned
      rw [← returned, one]
    · obtain ⟨_, _, returned⟩ := first_part returned
      rw [Result.ok.injEq] at returned
      rw [← returned]
  · obtain ⟨_, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    rw [← returned]

/-- The instructions of either kind tell that they did the whole work, one compression for each block. -/
theorem run_whole_tells {instructions : instruction_lanes.sha_or_avx2.X86Lanes} {start : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : Option Std.Usize × whole_work.Work}
    (returned : instruction_lanes.sha_or_avx2.X86Lanes.run_whole instructions start
      (whole_work.Work.Blocks { blocks, outputs }) = ok answer) : answer.1 = some (Slice.len blocks) := by
  unfold instruction_lanes.sha_or_avx2.X86Lanes.run_whole at returned
  cases instructions with
  | ShaNi lanes => exact run_whole_sha_tells returned
  | Avx2 lanes =>
    dsimp only at returned
    obtain ⟨⟨told, done⟩, run_is, returned⟩ := first_part returned
    unfold avx2_lanes.Avx2Lanes.run_whole avx2_tweakable.run at run_is
    obtain ⟨from_, _, run_is⟩ := first_part run_is
    dsimp only at run_is
    obtain ⟨⟨counted, back⟩, blocks_run, run_is⟩ := first_part run_is
    obtain ⟨⟨compressions, written⟩, told_is, blocks_run⟩ := first_part blocks_run
    have tells := avx2_blocks_tell told_is
    simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at blocks_run
    simp only [uncurry_apply_pair] at run_is
    obtain ⟨_, _, run_is⟩ := first_part run_is
    simp only [Result.ok.injEq, Prod.mk.injEq] at run_is
    simp only [uncurry_apply_pair, Result.ok.injEq] at returned
    rw [← returned, ← run_is.1, ← blocks_run.1]
    exact congrArg some tells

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
    have told_is := run_whole_tells run_is
    subst told_is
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
