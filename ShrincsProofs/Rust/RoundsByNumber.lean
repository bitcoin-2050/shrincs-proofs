/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The schedule and the rounds of a block, by their number: for an engine that does not keep the whole schedule, or that does
its rounds in several places.
-/
import ShrincsProofs.Spec.Sha256Lemmas
import Mathlib.Data.List.Basic

open ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Rust.RoundsByNumber

/-- `W_t` of a block. -/
def wordAt (block : List Word) (t : Nat) : Word := (schedule block 48).getD t 0

theorem schedule_length (block : List Word) (count : Nat) : (schedule block count).length = block.length + count := by
  induction count with
  | zero => rfl
  | succ count induction_hypothesis => simp [schedule, induction_hypothesis]; omega

/-- The words already there do not change when more are added. -/
theorem schedule_getD (block : List Word) (count more t : Nat) (inside : t < block.length + count) :
    (schedule block (count + more)).getD t 0 = (schedule block count).getD t 0 := by
  induction more with
  | zero => rfl
  | succ more induction_hypothesis =>
    rw [← Nat.add_assoc, schedule, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [schedule_length]; omega), ← List.getD_eq_getElem?_getD, induction_hypothesis]

/-- Section 6.2.2, step 1. -/
theorem wordAt_next (block : List Word) (length : block.length = 16) (t : Nat) (from_16 : 16 ≤ t) (inside : t < 64) :
    wordAt block t = smallSigma1 (wordAt block (t - 2)) + wordAt block (t - 7) + smallSigma0 (wordAt block (t - 15))
      + wordAt block (t - 16) := by
  obtain ⟨count, rfl⟩ : ∃ count, t = 16 + count := ⟨t - 16, by omega⟩
  have earlier (place : Nat) (before : place < 16 + count) :
      wordAt block place = (schedule block count).getD place 0 := by
    have := schedule_getD block count (48 - count) place (by omega)
    rwa [show count + (48 - count) = 48 by omega] at this
  have here : wordAt block (16 + count) = nextScheduleWord (schedule block count) := by
    have := schedule_getD block (count + 1) (48 - (count + 1)) (16 + count) (by omega)
    rw [show count + 1 + (48 - (count + 1)) = 48 by omega] at this
    rw [wordAt, this, schedule, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [schedule_length]; omega),
      schedule_length, length]
    simp
  rw [here, nextScheduleWord, earlier _ (by omega), earlier _ (by omega), earlier _ (by omega), earlier _ (by omega)]
  simp only [schedule_length, length]

/-- The variables after the first `count` rounds of a block. -/
def after (start : HashWords) (block : List Word) : Nat → HashWords
  | 0 => start
  | count + 1 => round (after start block count) (roundConstants.getD count 0) (wordAt block count)

theorem after_all (start : HashWords) (block : List Word) (length : block.length = 16) :
    after start block 64 = rounds start (schedule block 48) := by
  have pairs_length : (roundConstants.zip (schedule block 48)).length = 64 := by
    rw [List.length_zip, schedule_length, length]; rfl
  have up_to (count : Nat) (inside : count ≤ 64) : after start block count
      = ((roundConstants.zip (schedule block 48)).take count).foldl (fun words (constant, word) => round words constant word) start := by
    induction count with
    | zero => rfl
    | succ count induction_hypothesis =>
      have constant_inside : count < roundConstants.length := by have : roundConstants.length = 64 := rfl; omega
      have word_inside : count < (schedule block 48).length := by rw [schedule_length, length]; omega
      rw [after, induction_hypothesis (by omega), List.take_add_one, List.foldl_append,
        List.getElem?_eq_getElem (by rw [pairs_length]; omega), List.getElem_zip, wordAt,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem constant_inside,
        List.getElem?_eq_getElem word_inside]
      rfl
  rw [up_to 64 (by omega), List.take_of_length_le (by omega)]
  rfl

/-- The first sixteen words of the schedule are those of the block. -/
theorem wordAt_first (block : List Word) (t : Nat) (inside : t < block.length) :
    wordAt block t = block.getD t 0 := by
  have := schedule_getD block 0 48 t (by omega)
  simpa [wordAt, schedule] using this

end ShrincsProofs.Rust.RoundsByNumber
