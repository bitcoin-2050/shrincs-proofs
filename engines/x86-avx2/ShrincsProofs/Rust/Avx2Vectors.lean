/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of `src/avx2_vectors.rs` on eight words at once, as Aeneas translated them: each is an operation of FIPS
180-4 on the word at each place.
-/
import ShrincsProofs.Rust.Bytes
import ShrincsProofs.Rust.Chunks
import ShrincsProofs.Spec.Instructions.Avx2Lemmas

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.Chunks

namespace ShrincsProofs.Rust.Avx2Vectors

open bitcoin2050_shrincs

/-- The words that registers hold at one place. -/
def wordsAt (registers : List Avx2.Register) (place : Nat) : List Word := registers.map fun register =>
    Avx2.dword register place

/-- What a register holds at each of its eight places. -/
def Each (register : Avx2.Register) (value : Nat → Word) : Prop := ∀ place,
    place < 8 → Avx2.dword register place = value place

theorem sum_each (first second : Avx2.Register) :
    avx2_vectors.sum first second ⦃ sum => Each sum fun place => Avx2.dword first place + Avx2.dword second place ⦄ :=
      by
  unfold avx2_vectors.sum
  simp only [core.core_arch.x86.avx2._mm256_add_epi32, WP.spec_ok]
  exact Avx2.dword_ofDwords _

theorem repeated_each (word : Std.U32) : avx2_vectors.repeated word ⦃ all => Each all fun _ => word.bv ⦄ := by
  unfold avx2_vectors.repeated
  simp only [core.num.U32.cast_signed, bind_ok, core.core_arch.x86.avx._mm256_set1_epi32, WP.spec_ok]
  exact Avx2.dword_ofDwords _

theorem zero_each : avx2_vectors.zero ⦃ all => Each all fun _ => 0 ⦄ := by
  unfold avx2_vectors.zero
  simp only [core.core_arch.x86.avx._mm256_setzero_si256, WP.spec_ok]
  intro place _
  simp [Avx2.dword, Avx2.zero]

theorem round_constant_each (round : Std.Usize) (inside : round.val < 64) :
    avx2_vectors.round_constant round ⦃ all => Each all fun _ => roundConstants.getD round.val 0 ⦄ := by
  unfold avx2_vectors.round_constant
  apply WP.spec_bind (ShrincsProofs.Rust.Sha256.constant_read round inside)
  intro constant constant_is
  apply WP.spec_mono (repeated_each constant)
  intro all each place small
  rw [each place small, constant_is, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [roundConstants] using inside)]
  rfl

/-! ## The functions of section 4.1.2 -/

theorem choose_each (selector ifOne ifZero : Avx2.Register) :
    avx2_vectors.choose selector ifOne ifZero ⦃ chosen => Each chosen fun place =>
      choose (Avx2.dword selector place) (Avx2.dword ifOne place) (Avx2.dword ifZero place) ⦄ := by
  unfold avx2_vectors.choose
  simp only [core.core_arch.x86.avx2._mm256_and_si256, core.core_arch.x86.avx2._mm256_andnot_si256,
    core.core_arch.x86.avx2._mm256_or_si256, bind_ok, WP.spec_ok]
  intro place inside
  rw [Avx2.dword_por, Avx2.dword_pand, Avx2.dword_pandn _ _ _ inside]
  simp only [ShrincsProofs.Spec.Sha256.choose]
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, small, decide_true]
  cases (Avx2.dword selector place).getLsbD bit <;> simp

theorem majority_each (first second third : Avx2.Register) :
    avx2_vectors.majority first second third ⦃ most => Each most fun place =>
      majority (Avx2.dword first place) (Avx2.dword second place) (Avx2.dword third place) ⦄ := by
  unfold avx2_vectors.majority avx2_vectors.different_bits
  simp only [core.core_arch.x86.avx2._mm256_and_si256, core.core_arch.x86.avx2._mm256_xor_si256, bind_ok, WP.spec_ok]
  intro place _
  simp only [Avx2.dword_pxor, Avx2.dword_pand, majority]
  apply BitVec.eq_of_getLsbD_eq
  intro bit _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases (Avx2.dword first place).getLsbD bit <;> cases (Avx2.dword second place).getLsbD bit <;>
    cases (Avx2.dword third place).getLsbD bit <;> rfl

/-- Two shifts whose counts add up to 32 are a rotation. -/
theorem rotation_of_shifts (word : Word) (right left : Nat) (whole : right + left = 32) (some_bits : 0 < left) :
    (word >>> right) ^^^ (word <<< left) = word.rotateRight right := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    Nat.mod_eq_of_lt (by omega)]
  by_cases low : bit < 32 - right
  · simp [low, show bit < left by omega]
  · simp [low, small, show ¬ bit < left by omega, BitVec.getLsbD_of_ge word (right + bit) (by omega),
      show bit - left = bit - (32 - right) by omega]

theorem rotated_each (right left : Std.I32) (words : Avx2.Register) (whole : right.val + left.val = 32)
    (right_some : 0 < right.val) (left_some : 0 < left.val) (right_is : (immediateByte right).toNat = right.val.toNat)
    (left_is : (immediateByte left).toNat = left.val.toNat) :
    avx2_vectors.rotated right left words ⦃ turned => Each turned fun place =>
      (Avx2.dword words place).rotateRight right.val.toNat ⦄ := by
  unfold avx2_vectors.rotated avx2_vectors.different_bits
  step as ⟨ total, total_is ⟩
  have total_same : total = 32#i32 := by scalar_tac
  simp only [total_same, core.num.U32.cast_signed, bind_ok, core.core_arch.x86.avx2._mm256_srli_epi32,
    core.core_arch.x86.avx2._mm256_slli_epi32, core.core_arch.x86.avx2._mm256_xor_si256]
  have same : (32#i32 = (⟨core.num.U32.BITS.bv⟩ : Std.I32)) := by decide
  simp only [← same, massert, ite_true, bind_ok, WP.spec_ok]
  intro place inside
  rw [Avx2.dword_pxor, Avx2.dword_psrld _ _ (by rw [right_is]; omega) _ inside,
    Avx2.dword_pslld _ _ (by rw [left_is]; omega) _ inside, right_is, left_is,
      rotation_of_shifts _ right.val.toNat left.val.toNat (by omega) (by omega)]

/-- A sigma function made of three rotations. -/
theorem big_sigma_0_each (words : Avx2.Register) :
    avx2_vectors.big_sigma_0 words ⦃ mixed => Each mixed fun place => bigSigma0 (Avx2.dword words place) ⦄ := by
  unfold avx2_vectors.big_sigma_0
  apply WP.spec_bind (rotated_each 2#i32 30#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro first first_is
  apply WP.spec_bind (rotated_each 13#i32 19#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro second second_is
  simp only [avx2_vectors.different_bits, core.core_arch.x86.avx2._mm256_xor_si256, bind_ok]
  apply WP.spec_bind (rotated_each 22#i32 10#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro third third_is
  simp only [WP.spec_ok]
  intro place inside
  rw [Avx2.dword_pxor, Avx2.dword_pxor, first_is place inside, second_is place inside, third_is place inside]
  rfl

theorem big_sigma_1_each (words : Avx2.Register) :
    avx2_vectors.big_sigma_1 words ⦃ mixed => Each mixed fun place => bigSigma1 (Avx2.dword words place) ⦄ := by
  unfold avx2_vectors.big_sigma_1
  apply WP.spec_bind (rotated_each 6#i32 26#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro first first_is
  apply WP.spec_bind (rotated_each 11#i32 21#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro second second_is
  simp only [avx2_vectors.different_bits, core.core_arch.x86.avx2._mm256_xor_si256, bind_ok]
  apply WP.spec_bind (rotated_each 25#i32 7#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro third third_is
  simp only [WP.spec_ok]
  intro place inside
  rw [Avx2.dword_pxor, Avx2.dword_pxor, first_is place inside, second_is place inside, third_is place inside]
  rfl

theorem small_sigma_0_each (words : Avx2.Register) :
    avx2_vectors.small_sigma_0 words ⦃ mixed => Each mixed fun place => smallSigma0 (Avx2.dword words place) ⦄ := by
  unfold avx2_vectors.small_sigma_0
  apply WP.spec_bind (rotated_each 7#i32 25#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro first first_is
  apply WP.spec_bind (rotated_each 18#i32 14#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro second second_is
  simp only [avx2_vectors.different_bits, core.core_arch.x86.avx2._mm256_xor_si256, bind_ok,
    core.core_arch.x86.avx2._mm256_srli_epi32, WP.spec_ok]
  intro place inside
  rw [Avx2.dword_pxor, Avx2.dword_pxor, first_is place inside, second_is place inside,
    Avx2.dword_psrld _ _ (by decide) _ inside]
  rfl

theorem small_sigma_1_each (words : Avx2.Register) :
    avx2_vectors.small_sigma_1 words ⦃ mixed => Each mixed fun place => smallSigma1 (Avx2.dword words place) ⦄ := by
  unfold avx2_vectors.small_sigma_1
  apply WP.spec_bind (rotated_each 17#i32 15#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro first first_is
  apply WP.spec_bind (rotated_each 19#i32 13#i32 words (by decide) (by decide) (by decide) (by decide) (by decide));
    intro second second_is
  simp only [avx2_vectors.different_bits, core.core_arch.x86.avx2._mm256_xor_si256, bind_ok,
    core.core_arch.x86.avx2._mm256_srli_epi32, WP.spec_ok]
  intro place inside
  rw [Avx2.dword_pxor, Avx2.dword_pxor, first_is place inside, second_is place inside,
    Avx2.dword_psrld _ _ (by decide) _ inside]
  rfl

/-! ## Halves of words -/

theorem high_halves_each (words : Avx2.Register) :
    avx2_vectors.high_halves words ⦃ halves => Each halves fun place => Avx2.dword words place >>> 16 ⦄ := by
  unfold avx2_vectors.high_halves
  simp only [core.core_arch.x86.avx2._mm256_srli_epi32, WP.spec_ok]
  exact fun place inside => Avx2.dword_psrld _ _ (by decide) _ inside

theorem low_halves_raised_each (words : Avx2.Register) :
    avx2_vectors.low_halves_raised words ⦃ halves => Each halves fun place => Avx2.dword words place <<< 16 ⦄ := by
  unfold avx2_vectors.low_halves_raised
  simp only [core.core_arch.x86.avx2._mm256_slli_epi32, WP.spec_ok]
  exact fun place inside => Avx2.dword_pslld _ _ (by decide) _ inside

theorem straddled (high low : Word) : high <<< 16 ||| low >>> 16 = halvesJoined (lowHalf high) (highHalf low) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [halvesJoined, lowHalf, highHalf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and]
  by_cases lower : bit < 16
  · simp [lower]
  · simp [lower, show bit - 16 < 16 by omega, BitVec.getLsbD_of_ge low (16 + bit) (by omega)]

/-- The low half of a word, then the high half of another. -/
theorem straddling_each (high low : Avx2.Register) :
    avx2_vectors.straddling high low ⦃ words => Each words fun place =>
      halvesJoined (lowHalf (Avx2.dword high place)) (highHalf (Avx2.dword low place)) ⦄ := by
  unfold avx2_vectors.straddling
  apply WP.spec_bind (low_halves_raised_each high); intro raised raised_is
  apply WP.spec_bind (high_halves_each low); intro halves halves_are
  simp only [core.core_arch.x86.avx2._mm256_or_si256, WP.spec_ok]
  intro place inside
  rw [Avx2.dword_por, raised_is place inside, halves_are place inside, straddled]

/-! ## Choices -/

/-- A mask: in each place, only ones where the choice is made, only zeros elsewhere. -/
def Chooses (mask : Avx2.Register) (chosen : Nat → Bool) : Prop :=
  Each mask fun place => if chosen place then 0xffffffff else 0

theorem halved_each (words : Avx2.Register) :
    avx2_vectors.halved words ⦃ halves => Each halves fun place => Avx2.dword words place >>> 1 ⦄ := by
  unfold avx2_vectors.halved
  simp only [core.core_arch.x86.avx2._mm256_srli_epi32, WP.spec_ok]
  exact fun place inside => Avx2.dword_psrld _ _ (by decide) _ inside

theorem is_odd_each (words : Avx2.Register) :
    avx2_vectors.is_odd words ⦃ odd => Chooses odd fun place => (Avx2.dword words place).getLsbD 0 ⦄ := by
  unfold avx2_vectors.is_odd
  simp only [core.core_arch.x86.avx2._mm256_slli_epi32, core.core_arch.x86.avx2._mm256_srai_epi32, bind_ok, WP.spec_ok,
    show immediateByte 31#i32 = 31 by decide]
  exact fun place inside => Avx2.dword_low_bit_everywhere words place inside

theorem is_greater_each (first second : Avx2.Register) :
    avx2_vectors.is_greater first second ⦃ greater => Chooses greater fun place =>
      (Avx2.dword second place).slt (Avx2.dword first place) ⦄ := by
  unfold avx2_vectors.is_greater
  simp only [core.core_arch.x86.avx2._mm256_cmpgt_epi32, WP.spec_ok]
  exact fun place inside => Avx2.dword_pcmpgtd first second place inside

/-- In each place, the words of one value or those of another. -/
theorem selected_each (mask : Avx2.Register) (ifAll ifNone : Array Avx2.Register 4#usize) (chosen : Nat → Bool)
    (choice : Chooses mask chosen) :
    avx2_vectors.selected mask ifAll ifNone ⦃ values => ∀ place, place < 8 →
      wordsAt values.val place = if chosen place then wordsAt ifAll.val place else wordsAt ifNone.val place ⦄ := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := four_elements ifAll
  obtain ⟨n0, n1, n2, n3, rfl⟩ := four_elements ifNone
  unfold avx2_vectors.selected avx2_vectors.selected_loop
  apply WP.spec_mono (Loops.every_place_of_array
    (fun word old new => ∀ place, place < 8 → Avx2.dword new place
      = if chosen place then Avx2.dword ([a0, a1, a2, a3].getD word 0) place else Avx2.dword old place) _ _ ?_ ?_)
  · intro written each place inside
    obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements written
    obtain ⟨_, at0, good0⟩ := each 0 n0 rfl
    obtain ⟨_, at1, good1⟩ := each 1 n1 rfl
    obtain ⟨_, at2, good2⟩ := each 2 n2 rfl
    obtain ⟨_, at3, good3⟩ := each 3 n3 rfl
    cases at0; cases at1; cases at2; cases at3
    simp only [wordsAt, Array.make_val, List.map_cons, List.map_nil, good0 place inside, good1 place inside,
      good2 place inside, good3 place inside]
    cases chosen place <;> rfl
  · intro current word before inside current_is _
    have word_small : word.val < 4 := inside
    have all_is : [a0, a1, a2, a3][word.val]? = some ([a0, a1, a2, a3].getD word.val 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact word_small)]; rfl
    have all_read := read_place (length := 4#usize) [a0, a1, a2, a3] rfl word _ all_is
    have here : word < avx2_vectors.WORDS_PER_VALUE := by simp only [global_simps]; scalar_tac
    have read : Array.index_usize current word = ok before := by simp [Array.index_usize, current_is]
    unfold avx2_vectors.selected_loop.body
    simp only [here, ite_true, read, all_read, bind_ok, core.core_arch.x86.avx2._mm256_blendv_epi8,
      Loops.array_write current word _ _ current_is]
    step as ⟨ next, next_is ⟩
    refine ⟨_, next, rfl, next_is, fun place small => ?_⟩
    exact Avx2.dword_pblendvb _ _ _ _ small _ (choice place small)
  · intro current word beyond
    have past : ¬ word < avx2_vectors.WORDS_PER_VALUE := by simp only [global_simps]; scalar_tac
    unfold avx2_vectors.selected_loop.body
    simp only [past, ite_false, WP.spec_ok]

/-- Eight numbers, each in its place. -/
theorem load_words_each (words : Array Std.U32 8#usize) :
    avx2_vectors.load_words words ⦃ loaded => Each loaded fun place => (words.val.getD place 0#u32).bv ⦄ := by
  have length : words.val.length = 8 := by simp
  have listed : words.val = [words.val.getD 0 0#u32, words.val.getD 1 0#u32, words.val.getD 2 0#u32,
    words.val.getD 3 0#u32,
      words.val.getD 4 0#u32, words.val.getD 5 0#u32, words.val.getD 6 0#u32, words.val.getD 7 0#u32] := by
    match words.val, length with
    | [_, _, _, _, _, _, _, _], _ => rfl
  have read (place : Std.Usize) (inside : place.val < 8) :
      Array.index_usize words place = ok (words.val.getD place.val 0#u32) := by
    rw [Array.index_usize, List.getD_eq_getElem?_getD]
    have there : words.val[place.val]? = some (words.val[place.val]'(by omega)) := List.getElem?_eq_getElem _
    simp [there]
  unfold avx2_vectors.load_words
  simp only [read 0#usize (by decide), read 1#usize (by decide), read 2#usize (by decide), read 3#usize (by decide),
    read 4#usize (by decide), read 5#usize (by decide), read 6#usize (by decide), read 7#usize (by decide), bind_ok,
    core.num.U32.cast_signed, core.core_arch.x86.avx._mm256_setr_epi32, WP.spec_ok]
  intro place inside
  refine (Avx2.dword_ofDwords _ place inside).trans ?_
  revert place
  exact Avx2.eight_places rfl rfl rfl rfl rfl rfl rfl rfl

end ShrincsProofs.Rust.Avx2Vectors
