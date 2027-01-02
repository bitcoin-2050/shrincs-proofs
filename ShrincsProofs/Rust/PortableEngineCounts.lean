/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What it is for the engine of the crate to count blocks (`src/engine.rs`), and what its portable half adds to the counter
over many blocks. Every build of the crate has this half: `EngineCounts.lean` joins it to the engine of each.
-/
import ShrincsProofs.Rust.Returned
import ShrincsProofs.Rust.Sha256Stream

open Aeneas Aeneas.Std Result
open ShrincsProofs.Rust.Returned

namespace ShrincsProofs.Rust.EngineCounts

open bitcoin2050_shrincs

/-- Between `before` and `after`, the engine has counted `blocks` more, on the 64 bits of its counter. -/
def Counted (before after : engine.HashEngine) (blocks : Nat) : Prop :=
  after.compressions.val = (before.compressions.val + blocks) % 2 ^ 64

theorem counted_nothing (hashing : engine.HashEngine) : Counted hashing hashing 0 := by
  have small : hashing.compressions.val < 2 ^ 64 := hashing.compressions.bv.isLt
  unfold Counted
  omega

theorem Counted.and_then {first second third : engine.HashEngine} {some more : Nat} (before : Counted first second some)
    (after : Counted second third more) : Counted first third (some + more) := by
  unfold Counted at *
  omega

theorem count_counted {hashing after : engine.HashEngine} {blocks : Std.Usize}
    (returned : engine.HashEngine.count hashing blocks = ok after) : Counted hashing after blocks.val := by
  unfold engine.HashEngine.count at returned
  simp only [lift, bind_ok, Result.ok.injEq] at returned
  rw [← returned]
  exact Sha256Stream.count_bytes hashing.compressions blocks

/-! ## Many blocks, on the portable engine -/

/-- `hash_from_state_portable` counts the blocks it is given. -/
theorem hash_from_state_portable_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {blocks : Slice (Array Std.U8 64#usize)} {outputs : Slice (Array Std.U8 16#usize)}
    {answer : engine.HashEngine × Slice (Array Std.U8 16#usize)}
    (returned : engine.HashEngine.hash_from_state_portable hashing state blocks outputs = ok answer) :
    Counted hashing answer.1 blocks.length := by
  unfold engine.HashEngine.hash_from_state_portable at returned
  obtain ⟨counting, counting_is, returned⟩ := first_part returned
  have counted : Counted hashing counting blocks.length := by
    simpa using count_counted counting_is
  obtain ⟨⟨written, made⟩, _, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  split at returned
  · obtain ⟨last, _, returned⟩ := first_part returned
    obtain ⟨next, _, returned⟩ := first_part returned
    obtain ⟨output, _, returned⟩ := first_part returned
    obtain ⟨all, _, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    rwa [← returned]
  · rw [Result.ok.injEq] at returned
    rwa [← returned]

/-- `compress_whole_blocks_portable` counts the whole blocks of its bytes. -/
theorem compress_whole_blocks_portable_counted {hashing : engine.HashEngine} {state : Array Std.U32 8#usize}
    {data : Slice Std.U8} {position : Std.Usize} (inside : position.val ≤ data.length)
    {answer : Std.Usize × engine.HashEngine × Array Std.U32 8#usize}
    (returned : engine.HashEngine.compress_whole_blocks_portable hashing state data position = ok answer) :
    Counted hashing answer.2.1 ((data.length - position.val) / 64) := by
  have size := Sha256Stream.block_size
  unfold engine.HashEngine.compress_whole_blocks_portable
    engine.HashEngine.compress_whole_blocks_portable_loop at returned
  refine loop_kept
    (fun current : engine.HashEngine × Array Std.U32 8#usize × Std.Usize =>
      position.val ≤ current.2.2.val ∧ current.2.2.val ≤ data.length ∧ (current.2.2.val - position.val) % 64 = 0 ∧
        Counted hashing current.1 ((current.2.2.val - position.val) / 64))
    (fun last => Counted hashing last.2.1 ((data.length - position.val) / 64)) ?_
    ⟨le_refl _, inside, by simp, by simpa using counted_nothing hashing⟩ returned
  rintro ⟨hashingNow, stateNow, positionNow⟩ next ⟨after_first, before_end, aligned, counted⟩ returned
  dsimp only at after_first before_end aligned counted
  unfold engine.HashEngine.compress_whole_blocks_portable_loop.body at returned
  obtain ⟨remaining, remaining_is, returned⟩ := first_part returned
  have remaining_value : remaining.val = data.length - positionNow.val := by
    have := (kept (Usize.sub_spec (x := Slice.len data) (y := positionNow) (by simpa using before_end)) remaining_is).1
    simpa using this
  split at returned
  · rename_i whole_block
    have enough : 64 ≤ data.length - positionNow.val := by scalar_tac
    obtain ⟨blockEnd, blockEnd_is, returned⟩ := first_part returned
    have blockEnd_value : blockEnd.val = positionNow.val + 64 := by
      have := kept (Usize.add_spec (by scalar_tac)) blockEnd_is
      omega
    obtain ⟨range, range_is, returned⟩ := first_part returned
    obtain ⟨range_length, _⟩ := kept (Copies.read_range data positionNow blockEnd (by omega) (by omega)) range_is
    obtain ⟨read, read_is, returned⟩ := first_part returned
    obtain ⟨block, rfl, _⟩ := kept (Sha256Stream.block_at_spec range (by omega)) read_is
    dsimp only at returned
    obtain ⟨stateNext, _, returned⟩ := first_part returned
    obtain ⟨hashingNext, hashingNext_is, returned⟩ := first_part returned
    rw [Result.ok.injEq] at returned
    subst returned
    have one_more := counted.and_then (count_counted hashingNext_is)
    have one : (1#usize : Std.Usize).val = 1 := rfl
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    have blocks_now : (blockEnd.val - position.val) / 64
        = (positionNow.val - position.val) / 64 + (1#usize : Std.Usize).val := by omega
    rw [blocks_now]
    exact one_more
  · rename_i no_block
    have short : data.length - positionNow.val < 64 := by scalar_tac
    rw [Result.ok.injEq] at returned
    subst returned
    dsimp only
    rwa [show (data.length - position.val) / 64 = (positionNow.val - position.val) / 64 by omega]

end ShrincsProofs.Rust.EngineCounts
