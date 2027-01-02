/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the SHA instructions of x86-64 processors do, in the words of FIPS 180-4: `SHA256RNDS2` is two rounds, and
`SHA256MSG1` then `SHA256MSG2` are the next four words of the schedule.
-/
import ShrincsProofs.Spec.Instructions.X86

namespace ShrincsProofs.Spec.Instructions.X86

open ShrincsProofs.Spec.Sha256

/-! ## Double words in and out of a register -/

theorem dword0_ofDwords (dword3 dword2 dword1 dword0 : Word) : dword (ofDwords dword3 dword2 dword1 dword0) 0 = dword0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [dword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [inside]

theorem dword1_ofDwords (dword3 dword2 dword1 dword0 : Word) : dword (ofDwords dword3 dword2 dword1 dword0) 1 = dword1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [dword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above : ¬ 32 + bit < 32 := by omega
  simp [inside, above]

theorem dword2_ofDwords (dword3 dword2 dword1 dword0 : Word) : dword (ofDwords dword3 dword2 dword1 dword0) 2 = dword2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [dword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above0 : ¬ 64 + bit < 32 := by omega
  have above1 : ¬ 64 + bit - 32 < 32 := by omega
  have place : 64 + bit - 32 - 32 = bit := by omega
  simp [inside, above0, above1, place]

theorem dword3_ofDwords (dword3 dword2 dword1 dword0 : Word) : dword (ofDwords dword3 dword2 dword1 dword0) 3 = dword3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [dword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above0 : ¬ 96 + bit < 32 := by omega
  have above1 : ¬ 96 + bit - 32 < 32 := by omega
  have above2 : ¬ 96 + bit - 32 - 32 < 32 := by omega
  have place : 96 + bit - 32 - 32 - 32 = bit := by omega
  simp [inside, above0, above1, above2, place]

/-- The four double words of a register, the one in the lowest place first. -/
def dwords (register : Register) : List Word := [dword register 0, dword register 1, dword register 2, dword register 3]

theorem dwords_ofDwords (dword3 dword2 dword1 dword0 : Word) :
    dwords (ofDwords dword3 dword2 dword1 dword0) = [dword0, dword1, dword2, dword3] := by
  simp only [dwords, dword0_ofDwords, dword1_ofDwords, dword2_ofDwords, dword3_ofDwords]

/-! ## The general instructions -/

theorem dword_paddd (destination source : Register) :
    dwords (paddd destination source) = [dword destination 0 + dword source 0, dword destination 1 + dword source 1,
      dword destination 2 + dword source 2, dword destination 3 + dword source 3] := by
  rw [paddd, dwords_ofDwords]

/-- Shifting a register by whole double words, then taking the lowest one. -/
theorem shifted_dword (source : Register) (position : Nat) :
    (source >>> (position * 32)).extractLsb' 0 32 = dword source position := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, inside, decide_true, Bool.true_and,
    Nat.zero_add, Nat.mul_comm]

theorem pextrd0 (source : Register) : pextrd source 0 = dword source 0 := shifted_dword source 0
theorem pextrd1 (source : Register) : pextrd source 1 = dword source 1 := shifted_dword source 1
theorem pextrd2 (source : Register) : pextrd source 2 = dword source 2 := shifted_dword source 2
theorem pextrd3 (source : Register) : pextrd source 3 = dword source 3 := shifted_dword source 3

/-- `PSHUFD` with the immediate `0x0e`: the two highest double words come down. -/
theorem pshufd_high_to_low (source : Register) :
    dword (pshufd source 0x0e) 0 = dword source 2 ∧ dword (pshufd source 0x0e) 1 = dword source 3 := by
  rw [pshufd, dword0_ofDwords, dword1_ofDwords]
  exact ⟨shifted_dword source 2, shifted_dword source 3⟩

/-- `PALIGNR` by four bytes: three double words of the source, then the lowest of the destination. -/
theorem palignr_one_dword (destination source : Register) :
    dwords (palignr destination source 4) = [dword source 1, dword source 2, dword source 3, dword destination 0] := by
  have bits (position bit : Nat) (inside : bit < 32) (low : position < 4) :
      (dword (palignr destination source 4) position).getLsbD bit
        = if 32 * position + bit + 32 < 128 then source.getLsbD (32 * position + bit + 32)
          else destination.getLsbD (32 * position + bit + 32 - 128) := by
    have within : 32 * position + bit < 128 := by omega
    have order : 32 + (32 * position + bit) = 32 * position + bit + 32 := by omega
    simp only [dword, palignr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    simp [inside, within, order]
  simp only [dwords, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro bit inside <;> rw [bits _ bit inside (by omega)] <;>
    simp only [dword, BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and]
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), show 32 * 3 + bit + 32 - 128 = 32 * 0 + bit by omega]

/-! ## Two rounds -/

/-- The eight variables, in the two registers where the instructions want them: `ABEF` and `CDGH`. -/
def hashOf (abef cdgh : Register) : HashWords :=
  ⟨dword abef 3, dword abef 2, dword cdgh 3, dword cdgh 2, dword abef 1, dword abef 0, dword cdgh 1, dword cdgh 0⟩

/-- **`SHA256RNDS2` is two rounds**: what it gives is the next `ABEF`, and the `ABEF` of before is the next `CDGH`. -/
theorem sha256rnds2_is_two_rounds (abef cdgh sums : Register) (constant0 word0 constant1 word1 : Word)
    (sum0 : dword sums 0 = word0 + constant0) (sum1 : dword sums 1 = word1 + constant1) :
    hashOf (sha256rnds2 cdgh abef sums) abef = round (round (hashOf abef cdgh) constant0 word0) constant1 word1 := by
  simp only [hashOf, sha256rnds2, nextVariables, round, dword0_ofDwords, dword1_ofDwords, dword2_ofDwords,
    dword3_ofDwords, sum0, sum1, HashWords.mk.injEq]
  refine ⟨?_, ?_, trivial, trivial, ?_, ?_, trivial, trivial⟩ <;> ac_rfl

/-! ## Four words of the schedule -/

/-- **`SHA256MSG1` then `SHA256MSG2` are the next four words of the schedule**, with the word seven back added in
between: each `W_t` is that of section 6.2.2, step 1, for the sixteen words before it. -/
theorem next_four_words (words0 words1 words2 words3 : Register) :
    let next := sha256msg2 (paddd (sha256msg1 words0 words1) (palignr words3 words2 4)) words3
    dword next 0 = smallSigma1 (dword words3 2) + dword words2 1 + smallSigma0 (dword words0 1) + dword words0 0 ∧
    dword next 1 = smallSigma1 (dword words3 3) + dword words2 2 + smallSigma0 (dword words0 2) + dword words0 1 ∧
    dword next 2 = smallSigma1 (dword next 0) + dword words2 3 + smallSigma0 (dword words0 3) + dword words0 2 ∧
    dword next 3 = smallSigma1 (dword next 1) + dword words3 0 + smallSigma0 (dword words1 0) + dword words0 3 := by
  have seven_back := palignr_one_dword words3 words2
  simp only [dwords, List.cons.injEq, and_true] at seven_back
  obtain ⟨back0, back1, back2, back3⟩ := seven_back
  simp only [sha256msg2, sha256msg1, paddd, dword0_ofDwords, dword1_ofDwords, dword2_ofDwords, dword3_ofDwords,
    back0, back1, back2, back3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl

end ShrincsProofs.Spec.Instructions.X86
