/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the proofs of an incremental SHA-256 need from the specification: a message is hashed block after
block, and the bytes after the last whole block wait.
-/
import ShrincsProofs.Spec.Sha256
import Mathlib.Data.List.Basic

namespace ShrincsProofs.Spec.Sha256

/-- Cutting two lists into pieces, when the first is a whole number of pieces. -/
theorem pieces_append {α : Type} (size count more : Nat) (first rest : List α)
    (whole : first.length = size * count) :
    pieces size (first ++ rest) (count + more) = pieces size first count ++ pieces size rest more := by
  induction count generalizing first with
  | zero =>
    have empty : first = [] := List.length_eq_zero_iff.mp (by simpa using whole)
    simp [empty, pieces]
  | succ count inductive_step =>
    have enough : size ≤ first.length := by rw [whole, Nat.mul_succ]; omega
    have rest_whole : (first.drop size).length = size * count := by
      rw [List.length_drop, whole, Nat.mul_succ]; omega
    have order : count + 1 + more = (count + more) + 1 := by omega
    rw [order]
    simp only [pieces, List.take_append_of_le_length enough, List.drop_append_of_le_length enough,
      inductive_step _ rest_whole, List.cons_append]

/-- Whole blocks first, then the rest. -/
theorem hashBlocks_append (start : HashWords) (first rest : List Nat) (whole : first.length % 64 = 0) :
    hashBlocks start (first ++ rest) = hashBlocks (hashBlocks start first) rest := by
  have length : first.length = 64 * (first.length / 64) := by omega
  have count : (first ++ rest).length / 64 = first.length / 64 + rest.length / 64 := by
    rw [List.length_append]; omega
  unfold hashBlocks
  rw [count, pieces_append 64 _ _ first rest length, List.foldl_append]

/-- Less than a block changes nothing: it waits. -/
theorem hashBlocks_short (start : HashWords) (rest : List Nat) (short : rest.length < 64) :
    hashBlocks start rest = start := by
  have none : rest.length / 64 = 0 := by omega
  simp [hashBlocks, none, pieces]

theorem hashBlocks_block (start : HashWords) (block : List Nat) (length : block.length = 64) :
    hashBlocks start block = compress start (blockWords block) := by
  have all : block.take 64 = block := List.take_of_length_le (by omega)
  simp [hashBlocks, length, pieces, all]

/-- The bytes after the last whole block play no part. -/
theorem hashBlocks_whole_part (start : HashWords) (message : List Nat) :
    hashBlocks start (message.take (64 * (message.length / 64))) = hashBlocks start message := by
  have whole : (message.take (64 * (message.length / 64))).length % 64 = 0 := by
    rw [List.length_take]; omega
  have short : (message.drop (64 * (message.length / 64))).length < 64 := by
    rw [List.length_drop]; omega
  conv_rhs => rw [← List.take_append_drop (64 * (message.length / 64)) message]
  rw [hashBlocks_append start _ _ whole, hashBlocks_short _ _ short]

theorem bigEndian_length (count value : Nat) : (bigEndian count value).length = count := by
  simp [bigEndian]

end ShrincsProofs.Spec.Sha256
