/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of `src/arm_vectors.rs` on four words at once, as Aeneas translated them: each is an operation of FIPS 180-4
on the word at each place, or moves the words.
-/
import ShrincsProofs.Rust.ArmNodes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmVectors

open bitcoin2050_shrincs

/-- What a register holds at each of its four places. -/
def Each (register : Arm.Register) (value : Nat → Word) : Prop := ∀ place, place < 4 → Arm.word register place = value place

theorem each_words {register : Arm.Register} {value : Nat → Word} (each : Each register value) :
    Arm.words register = [value 0, value 1, value 2, value 3] := by
  simp only [Arm.words, each 0 (by omega), each 1 (by omega), each 2 (by omega), each 3 (by omega)]

theorem sum_each (first second : Arm.Register) :
    arm_vectors.sum first second ⦃ sum => Each sum fun place => Arm.word first place + Arm.word second place ⦄ := by
  unfold arm_vectors.sum
  simp only [core.core_arch.arm_shared.neon.generated.vaddq_u32, WP.spec_ok]
  exact Arm.word_addWords first second

theorem repeated_each (word : Std.U32) : arm_vectors.repeated word ⦃ all => Each all fun _ => word.bv ⦄ := by
  unfold arm_vectors.repeated
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32, WP.spec_ok]
  exact fun place inside => Arm.word_ofWords _ place inside

theorem zero_each : arm_vectors.zero ⦃ all => Each all fun _ => 0 ⦄ := by
  unfold arm_vectors.zero
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_u32, WP.spec_ok]
  exact fun place inside => Arm.word_ofWords _ place inside

theorem round_constant_each (round : Std.Usize) (inside : round.val < 64) :
    arm_vectors.round_constant round ⦃ all => Each all fun _ => roundConstants.getD round.val 0 ⦄ := by
  unfold arm_vectors.round_constant
  apply WP.spec_bind (ShrincsProofs.Rust.Sha256.constant_read round inside)
  intro constant constant_is
  apply WP.spec_mono (repeated_each constant)
  intro all each place small
  rw [each place small, constant_is, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [roundConstants] using inside)]
  rfl

/-! ## The functions of section 4.1.2 -/

theorem choose_each (selector ifOne ifZero : Arm.Register) :
    arm_vectors.choose selector ifOne ifZero ⦃ chosen => Each chosen fun place =>
      choose (Arm.word selector place) (Arm.word ifOne place) (Arm.word ifZero place) ⦄ := by
  unfold arm_vectors.choose
  simp only [core.core_arch.arm_shared.neon.generated.vbslq_u32, WP.spec_ok]
  intro place inside
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [Arm.bsl, Arm.word, choose, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, small, decide_true, Bool.true_and]
  cases selector.getLsbD (32 * place + bit) <;> cases ifOne.getLsbD (32 * place + bit) <;>
    cases ifZero.getLsbD (32 * place + bit) <;> rfl

theorem majority_each (first second third : Arm.Register) :
    arm_vectors.majority first second third ⦃ most => Each most fun place =>
      majority (Arm.word first place) (Arm.word second place) (Arm.word third place) ⦄ := by
  unfold arm_vectors.majority
  simp only [core.core_arch.arm_shared.neon.generated.veorq_u32, core.core_arch.arm_shared.neon.generated.vbslq_u32,
    bind_ok, WP.spec_ok]
  intro place inside
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [Arm.bsl, Arm.eor, Arm.word, majority, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_and,
    small, decide_true, Bool.true_and]
  cases first.getLsbD (32 * place + bit) <;> cases second.getLsbD (32 * place + bit) <;>
    cases third.getLsbD (32 * place + bit) <;> rfl

theorem word_shl (register : Arm.Register) (shift place : Nat) (inside : place < 4) :
    Arm.word (Arm.shl register shift) place = Arm.word register place <<< shift := Arm.word_ofWords _ place inside

theorem word_sri (destination register : Arm.Register) (shift place : Nat) (inside : place < 4) :
    Arm.word (Arm.sri destination register shift) place = (Arm.word destination place &&& ~~~(BitVec.allOnes 32 >>> shift))
      ||| (Arm.word register place >>> shift) := Arm.word_ofWords _ place inside

theorem word_sli (destination register : Arm.Register) (shift place : Nat) (inside : place < 4) :
    Arm.word (Arm.sli destination register shift) place = (Arm.word destination place &&& ~~~(BitVec.allOnes 32 <<< shift))
      ||| (Arm.word register place <<< shift) := Arm.word_ofWords _ place inside

theorem word_eor (first second : Arm.Register) (place : Nat) :
    Arm.word (Arm.eor first second) place = Arm.word first place ^^^ Arm.word second place := by
  rw [BitVec.xor_comm]
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp [Arm.eor, Arm.word, small]

/-- A shift one way, then the other way into what it left empty, is a rotation. -/
theorem rotated (word : Word) (left right : Nat) (whole : left + right = 32) (some_left : 0 < left) (some_right : 0 < right) :
    (word <<< left &&& ~~~(BitVec.allOnes 32 >>> right)) ||| (word >>> right) = word.rotateRight right := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_rotateRight, small, decide_true, Bool.true_and, Nat.mod_eq_of_lt (show right < 32 by omega)]
  by_cases low : bit < 32 - right
  · simp [low, show bit < left by omega, show right + bit < 32 by omega]
  · simp [low, show ¬ bit < left by omega, show ¬ right + bit < 32 by omega, show bit - (32 - right) = bit - left by omega,
      BitVec.getLsbD_of_ge word (right + bit) (by omega)]

theorem big_sigma_1_each (words : Arm.Register) :
    arm_vectors.big_sigma_1 words ⦃ sigma => Each sigma fun place => bigSigma1 (Arm.word words place) ⦄ := by
  unfold arm_vectors.big_sigma_1
  simp only [core.core_arch.arm_shared.neon.generated.veorq_u32, core.core_arch.arm_shared.neon.generated.vshlq_n_u32,
    core.core_arch.aarch64.neon.generated.vsriq_n_u32, bind_ok, WP.spec_ok, show immediate 26#i32 = 26 by decide,
    show immediate 6#i32 = 6 by decide, show immediate 21#i32 = 21 by decide, show immediate 11#i32 = 11 by decide,
    show immediate 7#i32 = 7 by decide, show immediate 25#i32 = 25 by decide]
  intro place inside
  rw [word_eor, word_eor, word_sri _ _ _ _ inside, word_sri _ _ _ _ inside, word_sri _ _ _ _ inside,
    word_shl _ _ _ inside, word_shl _ _ _ inside, word_shl _ _ _ inside, rotated _ 26 6 rfl (by omega) (by omega),
    rotated _ 21 11 rfl (by omega) (by omega), rotated _ 7 25 rfl (by omega) (by omega)]
  rfl

theorem big_sigma_0_each (words : Arm.Register) :
    arm_vectors.big_sigma_0 words ⦃ sigma => Each sigma fun place => bigSigma0 (Arm.word words place) ⦄ := by
  unfold arm_vectors.big_sigma_0
  simp only [core.core_arch.arm_shared.neon.generated.veorq_u32, core.core_arch.arm_shared.neon.generated.vshlq_n_u32,
    core.core_arch.aarch64.neon.generated.vsriq_n_u32, bind_ok, WP.spec_ok, show immediate 30#i32 = 30 by decide,
    show immediate 2#i32 = 2 by decide, show immediate 19#i32 = 19 by decide, show immediate 13#i32 = 13 by decide,
    show immediate 10#i32 = 10 by decide, show immediate 22#i32 = 22 by decide]
  intro place inside
  rw [word_eor, word_eor, word_sri _ _ _ _ inside, word_sri _ _ _ _ inside, word_sri _ _ _ _ inside,
    word_shl _ _ _ inside, word_shl _ _ _ inside, word_shl _ _ _ inside, rotated _ 30 2 rfl (by omega) (by omega),
    rotated _ 19 13 rfl (by omega) (by omega), rotated _ 10 22 rfl (by omega) (by omega)]
  rfl

/-! ## Words moved -/

/-- One word of a register in each of four registers. -/
theorem words_apart_spec (words : Arm.Register) :
    arm_vectors.words_apart words ⦃ apart => ∃ w0 w1 w2 w3, apart = Array.make 4#usize [w0, w1, w2, w3] ∧
      Each w0 (fun _ => Arm.word words 0) ∧ Each w1 (fun _ => Arm.word words 1) ∧ Each w2 (fun _ => Arm.word words 2) ∧
      Each w3 (fun _ => Arm.word words 3) ⦄ := by
  unfold arm_vectors.words_apart
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32, bind_ok, WP.spec_ok]
  exact ⟨_, _, _, _, rfl, fun place inside => Arm.word_ofWords _ place inside,
    fun place inside => Arm.word_ofWords _ place inside, fun place inside => Arm.word_ofWords _ place inside,
    fun place inside => Arm.word_ofWords _ place inside⟩

theorem with_high_halves_each (high low : Arm.Register) :
    arm_vectors.with_high_halves high low ⦃ words => Each words fun place =>
      halvesJoined (highHalf (Arm.word high place)) (highHalf (Arm.word low place)) ⦄ := by
  unfold arm_vectors.with_high_halves
  simp only [core.core_arch.aarch64.neon.generated.vsriq_n_u32, WP.spec_ok, show immediate 16#i32 = 16 by decide]
  intro place inside
  rw [word_sri _ _ _ _ inside]
  beta_reduce
  generalize Arm.word high place = one
  generalize Arm.word low place = two
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [halvesJoined, highHalf, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and]
  by_cases lower : bit < 16
  · simp [lower, show 16 + bit < 32 by omega]
  · simp [lower, show ¬ 16 + bit < 32 by omega, show bit - 16 < 16 by omega, show 16 + (bit - 16) = bit by omega,
      BitVec.getLsbD_of_ge two (16 + bit) (by omega)]

theorem straddling_each (high low : Arm.Register) :
    arm_vectors.straddling high low ⦃ words => Each words fun place =>
      halvesJoined (lowHalf (Arm.word high place)) (highHalf (Arm.word low place)) ⦄ := by
  unfold arm_vectors.straddling arm_vectors.high_halves
  simp only [core.core_arch.arm_shared.neon.generated.vshrq_n_u32, core.core_arch.aarch64.neon.generated.vsliq_n_u32,
    bind_ok, WP.spec_ok, show immediate 16#i32 = 16 by decide]
  intro place inside
  rw [word_sli _ _ _ _ inside, show Arm.word (Arm.ushrWords low 16) place = Arm.word low place >>> 16 from
    Arm.word_ofWords _ place inside]
  beta_reduce
  generalize Arm.word high place = one
  generalize Arm.word low place = two
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [halvesJoined, highHalf, lowHalf, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and]
  by_cases lower : bit < 16
  · simp [lower]
  · simp [lower, show bit - 16 < 16 by omega, show bit - 16 < 32 by omega]

theorem words_trn1 (n m : Arm.Register) :
    Arm.words (Arm.trn1Words n m) = [Arm.word n 0, Arm.word m 0, Arm.word n 2, Arm.word m 2] := by
  simp only [Arm.words, Arm.trn1Words, Arm.word0_append, Arm.word1_append, Arm.word2_append, Arm.word3_append]

theorem words_trn2 (n m : Arm.Register) :
    Arm.words (Arm.trn2Words n m) = [Arm.word n 1, Arm.word m 1, Arm.word n 3, Arm.word m 3] := by
  simp only [Arm.words, Arm.trn2Words, Arm.word0_append, Arm.word1_append, Arm.word2_append, Arm.word3_append]

theorem doubleword_words (register : Arm.Register) (place : Nat) :
    Arm.doubleword register place = Arm.word register (2 * place + 1) ++ Arm.word register (2 * place) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [Arm.doubleword, Arm.word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases lower : bit < 32
  · simp [lower, small, show 32 * (2 * place) + bit = 64 * place + bit by omega]
  · simp [lower, small, show bit - 32 < 32 by omega, show 32 * (2 * place + 1) + (bit - 32) = 64 * place + bit by omega]

theorem words_of_doublewords (first second : Arm.Register) (one two : Nat) :
    Arm.words (Arm.doubleword second two ++ Arm.doubleword first one) = [Arm.word first (2 * one),
      Arm.word first (2 * one + 1), Arm.word second (2 * two), Arm.word second (2 * two + 1)] := by
  rw [doubleword_words, doubleword_words]
  exact ArmLanes.words_insUpperHalf _ _ _ _

/-- **Four registers turned into their columns.** -/
theorem transposed_spec (v0 v1 v2 v3 : Arm.Register) :
    arm_vectors.transposed (Array.make 4#usize [v0, v1, v2, v3]) ⦃ turned => ∀ place, place < 4 →
      ∃ register : Arm.Register, turned.val[place]? = some register ∧
        Arm.words register = [Arm.word v0 place, Arm.word v1 place, Arm.word v2 place, Arm.word v3 place] ⦄ := by
  unfold arm_vectors.transposed
  simp only [read_place [v0, v1, v2, v3] _ 0#usize v0 rfl, read_place [v0, v1, v2, v3] _ 1#usize v1 rfl,
    read_place [v0, v1, v2, v3] _ 2#usize v2 rfl, read_place [v0, v1, v2, v3] _ 3#usize v3 rfl, bind_ok,
    core.core_arch.aarch64.neon.generated.vtrn1q_u32, core.core_arch.aarch64.neon.generated.vtrn2q_u32,
    core.core_arch.aarch64.neon.generated.vtrn1q_u64, core.core_arch.aarch64.neon.generated.vtrn2q_u64,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u64, WP.spec_ok, Arm.trn1Doublewords, Arm.trn2Doublewords]
  have even (n m : Arm.Register) : Arm.word (Arm.trn1Words n m) 0 = Arm.word n 0 ∧ Arm.word (Arm.trn1Words n m) 1 = Arm.word m 0 ∧
      Arm.word (Arm.trn1Words n m) 2 = Arm.word n 2 ∧ Arm.word (Arm.trn1Words n m) 3 = Arm.word m 2 := by
    simpa [Arm.words] using words_trn1 n m
  have odd (n m : Arm.Register) : Arm.word (Arm.trn2Words n m) 0 = Arm.word n 1 ∧ Arm.word (Arm.trn2Words n m) 1 = Arm.word m 1 ∧
      Arm.word (Arm.trn2Words n m) 2 = Arm.word n 3 ∧ Arm.word (Arm.trn2Words n m) 3 = Arm.word m 3 := by
    simpa [Arm.words] using words_trn2 n m
  obtain ⟨e0, e1, e2, e3⟩ := even v0 v1
  obtain ⟨e4, e5, e6, e7⟩ := even v2 v3
  obtain ⟨o0, o1, o2, o3⟩ := odd v0 v1
  obtain ⟨o4, o5, o6, o7⟩ := odd v2 v3
  intro place inside
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, (words_of_doublewords _ _ 0 0).trans (by simp only [Nat.mul_zero, Nat.zero_add, e0, e1, e4, e5])⟩
  · exact ⟨_, rfl, (words_of_doublewords _ _ 0 0).trans (by simp only [Nat.mul_zero, Nat.zero_add, o0, o1, o4, o5])⟩
  · exact ⟨_, rfl, (words_of_doublewords _ _ 1 1).trans (by simp only [Nat.mul_one, Nat.reduceAdd, e2, e3, e6, e7])⟩
  · exact ⟨_, rfl, (words_of_doublewords _ _ 1 1).trans (by simp only [Nat.mul_one, Nat.reduceAdd, o2, o3, o6, o7])⟩

end ShrincsProofs.Rust.ArmVectors
