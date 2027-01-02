/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the SHA instructions of 64-bit Arm processors do, in the words of FIPS 180-4: `SHA256H` and `SHA256H2` are four
rounds, and `SHA256SU0` then `SHA256SU1` are the next four words of the schedule.
-/
import ShrincsProofs.Spec.Instructions.Arm

namespace ShrincsProofs.Spec.Instructions.Arm

open ShrincsProofs.Spec.Sha256

/-! ## Words in and out of a register -/

theorem word0_append (word3 word2 word1 word0 : Word) :
    word (word3 ++ word2 ++ word1 ++ word0 : Register) 0 = word0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [inside]

theorem word1_append (word3 word2 word1 word0 : Word) :
    word (word3 ++ word2 ++ word1 ++ word0 : Register) 1 = word1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above : ¬ 32 + bit < 32 := by omega
  simp [inside, above]

theorem word2_append (word3 word2 word1 word0 : Word) :
    word (word3 ++ word2 ++ word1 ++ word0 : Register) 2 = word2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above0 : ¬ 64 + bit < 32 := by omega
  have above1 : ¬ 64 + bit - 32 < 32 := by omega
  have place : 64 + bit - 32 - 32 = bit := by omega
  simp [inside, above0, above1, place]

theorem word3_append (word3 word2 word1 word0 : Word) :
    word (word3 ++ word2 ++ word1 ++ word0 : Register) 3 = word3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have above0 : ¬ 96 + bit < 32 := by omega
  have above1 : ¬ 96 + bit - 32 < 32 := by omega
  have above2 : ¬ 96 + bit - 32 - 32 < 32 := by omega
  have place : 96 + bit - 32 - 32 - 32 = bit := by omega
  simp [inside, above0, above1, above2, place]

/-- The four words of a register, the lowest first: the order of the message. -/
def words (register : Register) : List Word := [word register 0, word register 1, word register 2, word register 3]

theorem words_length (register : Register) : (words register).length = 4 := rfl

theorem word_ofWords (element : Nat → Word) (position : Nat) (inside : position < 4) :
    word (ofWords element) position = element position := by
  rcases (by omega : position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3) with rfl | rfl | rfl | rfl
  · exact word0_append ..
  · exact word1_append ..
  · exact word2_append ..
  · exact word3_append ..

theorem words_ofWords (element : Nat → Word) :
    words (ofWords element) = [element 0, element 1, element 2, element 3] := by
  simp only [words, word_ofWords _ 0 (by omega), word_ofWords _ 1 (by omega), word_ofWords _ 2 (by omega),
    word_ofWords _ 3 (by omega)]

/-- Two registers with the same words are the same. -/
theorem register_ext (first second : Register) (same : words first = words second) : first = second := by
  simp only [words, List.cons.injEq, and_true] at same
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  have read (register : Register) : register.getLsbD bit = (word register (bit / 32)).getLsbD (bit % 32) := by
    have place : 32 * (bit / 32) + bit % 32 = bit := by omega
    simp only [word, BitVec.getLsbD_extractLsb', place]
    simp [Nat.mod_lt]
  rw [read first, read second]
  rcases (by omega : bit / 32 = 0 ∨ bit / 32 = 1 ∨ bit / 32 = 2 ∨ bit / 32 = 3) with place | place | place | place <;>
    simp only [place, same]

/-- A register is made of its four words. -/
theorem register_is_its_words (register : Register) :
    register = word register 3 ++ word register 2 ++ word register 1 ++ word register 0 :=
  register_ext _ _ (by simp only [words, word0_append, word1_append, word2_append, word3_append])

theorem words_addWords (n m : Register) :
    words (addWords n m) = [word n 0 + word m 0, word n 1 + word m 1, word n 2 + word m 2, word n 3 + word m 3] :=
  words_ofWords _

theorem word_addWords (n m : Register) (position : Nat) (inside : position < 4) :
    word (addWords n m) position = word n position + word m position := word_ofWords _ position inside

/-! ## The functions of the instructions are those of FIPS 180-4 -/

theorem shaChoose_is (x y z : Word) : shaChoose x y z = choose x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [shaChoose, choose, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, inside, decide_true,
    Bool.true_and]
  cases x.getLsbD bit <;> cases y.getLsbD bit <;> cases z.getLsbD bit <;> rfl

theorem shaMajority_is (x y z : Word) : shaMajority x y z = majority x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit _
  simp only [shaMajority, majority, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD bit <;> cases y.getLsbD bit <;> cases z.getLsbD bit <;> rfl

/-! ## Four rounds -/

/-- The eight variables, in the two registers where the instructions want them: `a b c d` and `e f g h`. -/
def hashOf (abcd efgh : Register) : HashWords :=
  ⟨word abcd 0, word abcd 1, word abcd 2, word abcd 3, word efgh 0, word efgh 1, word efgh 2, word efgh 3⟩

/-- One turn of the loop of `SHA256hash` is one round. -/
theorem nextVariables_is_round (now : Variables) (constant scheduleWord sum : Word)
    (sum_is : sum = scheduleWord + constant) :
    hashOf (nextVariables now sum).x (nextVariables now sum).y = round (hashOf now.x now.y) constant scheduleWord := by
  simp only [hashOf, nextVariables, word0_append, word1_append, word2_append, word3_append, round, shaChoose_is,
    shaMajority_is, sum_is, shaHashSigma0, shaHashSigma1, bigSigma0, bigSigma1, HashWords.mk.injEq]
  refine ⟨?_, trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩ <;> ac_rfl

/-- **`SHA256H` and `SHA256H2` are four rounds.** -/
theorem sha256h_is_four_rounds (abcd efgh sums : Register) (constant word : Nat → Word)
    (sums_are : ∀ position, position < 4 → Arm.word sums position = word position + constant position) :
    hashOf (sha256h abcd efgh sums) (sha256h2 efgh abcd sums)
      = round (round (round (round (hashOf abcd efgh) (constant 0) (word 0)) (constant 1) (word 1))
          (constant 2) (word 2)) (constant 3) (word 3) := by
  rw [sha256h, sha256h2, sha256hash, nextVariables_is_round _ _ _ _ (sums_are 3 (by omega)),
    nextVariables_is_round _ _ _ _ (sums_are 2 (by omega)), nextVariables_is_round _ _ _ _ (sums_are 1 (by omega)),
    nextVariables_is_round _ _ _ _ (sums_are 0 (by omega))]

/-! ## Four words of the schedule -/

/-- **`SHA256SU0` then `SHA256SU1` are the next four words of the schedule**: each `W_t` is that of section 6.2.2,
step 1, for the sixteen words before it. -/
theorem next_four_words (words0 words1 words2 words3 : Register) :
    let next := sha256su1 (sha256su0 words0 words1) words2 words3
    word next 0 = smallSigma1 (word words3 2) + word words2 1 + smallSigma0 (word words0 1) + word words0 0 ∧
    word next 1 = smallSigma1 (word words3 3) + word words2 2 + smallSigma0 (word words0 2) + word words0 1 ∧
    word next 2 = smallSigma1 (word next 0) + word words2 3 + smallSigma0 (word words0 3) + word words0 2 ∧
    word next 3 = smallSigma1 (word next 1) + word words3 0 + smallSigma0 (word words1 0) + word words0 3 := by
  simp only [sha256su1, sha256su0, word_ofWords _ 0 (by omega), word_ofWords _ 1 (by omega),
    word_ofWords _ 2 (by omega), word_ofWords _ 3 (by omega), word0_append, word1_append, word2_append, word3_append,
    smallSigma0, smallSigma1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl

end ShrincsProofs.Spec.Instructions.Arm
