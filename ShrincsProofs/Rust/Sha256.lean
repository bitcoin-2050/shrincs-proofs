/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The portable SHA-256 of the Rust crate (`src/sha256_portable.rs`), as Aeneas translated it, computes the
compression of FIPS 180-4 as `Spec/Sha256.lean` writes it, for every state and every block: one block at a
time, and two at once.
-/
import ShrincsProofs.Spec.Sha256
import ShrincsProofs.Rust.Extracted.Crate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Rust.Sha256

open bitcoin2050_shrincs

/-! ## The six functions of section 4.1.2 -/

theorem choose_spec (x y z : Std.U32) :
    sha256_portable.choose x y z ⦃ result => result.bv = Spec.Sha256.choose x.bv y.bv z.bv ⦄ := by
  unfold sha256_portable.choose
  simp only [lift, bind_ok, WP.spec_ok]
  rfl

theorem majority_spec (x y z : Std.U32) :
    sha256_portable.majority x y z ⦃ result => result.bv = Spec.Sha256.majority x.bv y.bv z.bv ⦄ := by
  unfold sha256_portable.majority
  simp only [lift, bind_ok, WP.spec_ok]
  rfl

theorem big_sigma_zero_spec (x : Std.U32) :
    sha256_portable.big_sigma_zero x ⦃ result => result.bv = bigSigma0 x.bv ⦄ := by
  unfold sha256_portable.big_sigma_zero
  simp only [lift, bind_ok, WP.spec_ok]
  rfl

theorem big_sigma_one_spec (x : Std.U32) :
    sha256_portable.big_sigma_one x ⦃ result => result.bv = bigSigma1 x.bv ⦄ := by
  unfold sha256_portable.big_sigma_one
  simp only [lift, bind_ok, WP.spec_ok]
  rfl

theorem small_sigma_zero_spec (x : Std.U32) :
    sha256_portable.small_sigma_zero x ⦃ result => result.bv = smallSigma0 x.bv ⦄ := by
  unfold sha256_portable.small_sigma_zero
  simp only [lift, bind_ok]
  step as ⟨ shifted, _, shifted_bits ⟩
  simp only [UScalar.bv_xor, shifted_bits]
  rfl

theorem small_sigma_one_spec (x : Std.U32) :
    sha256_portable.small_sigma_one x ⦃ result => result.bv = smallSigma1 x.bv ⦄ := by
  unfold sha256_portable.small_sigma_one
  simp only [lift, bind_ok]
  step as ⟨ shifted, _, shifted_bits ⟩
  simp only [UScalar.bv_xor, shifted_bits]
  rfl

theorem next_word_spec (sixteenBack fifteenBack sevenBack twoBack : Std.U32) :
    sha256_portable.next_word sixteenBack fifteenBack sevenBack twoBack ⦃ result =>
      result.bv = smallSigma1 twoBack.bv + sevenBack.bv + smallSigma0 fifteenBack.bv + sixteenBack.bv ⦄ := by
  unfold sha256_portable.next_word
  apply WP.spec_bind (small_sigma_one_spec twoBack)
  intro first first_is
  simp only [lift, bind_ok]
  apply WP.spec_bind (small_sigma_zero_spec fifteenBack)
  intro second second_is
  simp only [WP.spec_ok, core.num.U32.wrapping_add_bv_eq, first_is, second_is]

/-! ## Rounds (section 6.2.2, step 3) -/

/-- The eight words of an array, as the specification names them. -/
def hashWordsOf (values : Array Std.U32 8#usize) : HashWords :=
  let word (position : Nat) : Word := (values.val.getD position 0#u32).bv
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

theorem hashWordsOf_make (a b c d e f g h : Std.U32) :
    hashWordsOf (Array.make 8#usize [a, b, c, d, e, f, g, h])
      = ⟨a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv⟩ := by
  simp [hashWordsOf, Array.make_val]

theorem eight_words (values : Array Std.U32 8#usize) :
    ∃ a b c d e f g h, values = Array.make 8#usize [a, b, c, d, e, f, g, h] := by
  have length : values.val.length = 8 := by simp
  match list : values.val, length with
  | [a, b, c, d, e, f, g, h], _ =>
    refine ⟨a, b, c, d, e, f, g, h, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- Reading a known array at a known place. -/
theorem read_known {length : Std.Usize} (values : List Std.U32) (right_length : values.length = length.val)
    (index : Std.Usize) (value : Std.U32) (there : values[index.val]? = some value) :
    Array.index_usize (Array.make length values right_length) index = ok value := by
  simp [Array.index_usize, Array.make, there]

/-- One round: the next `e` and the next `a`. The other six variables only change name. -/
theorem round_spec (a b c d e f g h constantPlusWord : Std.U32) (constant word : Word)
    (sum : constantPlusWord.bv = constant + word) :
    sha256_portable.round (Array.make 8#usize [a, b, c, d, e, f, g, h]) constantPlusWord ⦃ result =>
      let words := round ⟨a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv⟩ constant word
      result.1.bv = words.e ∧ result.2.bv = words.a ⦄ := by
  unfold sha256_portable.round
  rw [read_known _ _ 0#usize a rfl, read_known _ _ 1#usize b rfl, read_known _ _ 2#usize c rfl,
    read_known _ _ 3#usize d rfl, read_known _ _ 4#usize e rfl, read_known _ _ 5#usize f rfl,
    read_known _ _ 6#usize g rfl, read_known _ _ 7#usize h rfl]
  simp only [bind_ok, lift]
  apply WP.spec_bind (big_sigma_one_spec e); intro sigma1 sigma1_is
  apply WP.spec_bind (choose_spec e f g); intro chosen chosen_is
  apply WP.spec_bind (big_sigma_zero_spec a); intro sigma0 sigma0_is
  apply WP.spec_bind (majority_spec a b c); intro major major_is
  simp only [WP.spec_ok, core.num.U32.wrapping_add_bv_eq, sigma1_is, chosen_is, sigma0_is, major_is, sum,
    round, BitVec.add_assoc, and_self]

/-- The rounds `first` to `first + count - 1`, on their constants and the words given. -/
def roundsFrom (first : Nat) (words : HashWords) (scheduleWords : List Word) : HashWords :=
  ((roundConstants.drop first).zip scheduleWords).foldl
    (fun words (constant, word) => round words constant word) words

theorem roundsFrom_cons (first : Nat) (words : HashWords) (word : Word) (rest : List Word)
    (inside : first < roundConstants.length) :
    roundsFrom first words (word :: rest)
      = roundsFrom (first + 1) (round words roundConstants[first] word) rest := by
  unfold roundsFrom
  rw [List.drop_eq_getElem_cons inside, List.zip_cons_cons, List.foldl_cons]

theorem constant_read (index : Std.Usize) (inside : index.val < 64) :
    Array.index_usize sha256_portable.ROUND_CONSTANTS index ⦃ constant =>
      constant.bv = roundConstants[index.val]'(by simpa [roundConstants] using inside) ⦄ := by
  have same : sha256_portable.ROUND_CONSTANTS.val.map (·.bv) = roundConstants := by
    unfold sha256_portable.ROUND_CONSTANTS; rfl
  have length_inside : index.val < sha256_portable.ROUND_CONSTANTS.length := by simpa using inside
  step as ⟨ constant, constant_is ⟩
  rw [constant_is]
  simp only [← same, List.getElem_map]

/-- One round of the code, on the constant it reads: the rest of the code goes on from the words of the
specification after that round. -/
theorem one_round (index : Std.Usize) (position : Nat) (inside : position < 64) (index_is : index.val = position)
    (a b c d e f g h word : Std.U32) (words : List Word)
    (rest : Std.U32 → Std.U32 → Result (Array Std.U32 8#usize))
    (next : ∀ nextE nextA, rest nextE nextA ⦃ result => hashWordsOf result = roundsFrom (position + 1)
      ⟨nextA.bv, a.bv, b.bv, c.bv, nextE.bv, e.bv, f.bv, g.bv⟩ words ⦄) :
    (do
      let constant ← Array.index_usize sha256_portable.ROUND_CONSTANTS index
      let (nextE, nextA) ← sha256_portable.round (Array.make 8#usize [a, b, c, d, e, f, g, h])
        (core.num.U32.wrapping_add word constant)
      rest nextE nextA) ⦃ result => hashWordsOf result = roundsFrom position
        ⟨a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv⟩ (word.bv :: words) ⦄ := by
  apply WP.spec_bind (constant_read index (by omega))
  intro constant constant_is
  apply WP.spec_bind (round_spec a b c d e f g h _ constant.bv word.bv (by
    rw [core.num.U32.wrapping_add_bv_eq, BitVec.add_comm]))
  rintro ⟨nextE, nextA⟩ ⟨nextE_is, nextA_is⟩
  apply WP.spec_mono (next nextE nextA)
  intro result result_is
  have in_list : position < roundConstants.length := inside
  have same_constant : constant.bv = roundConstants[position] := by
    rw [constant_is]; congr 1
  rw [result_is, roundsFrom_cons _ _ _ _ in_list, ← same_constant]
  simp only at nextE_is nextA_is
  rw [nextE_is, nextA_is]
  rfl

/-- The same round, on the constant at `first + offset`. -/
theorem one_round_at (first offset : Std.Usize) (position : Nat) (inside : position < 64)
    (at_position : position = first.val + offset.val) (a b c d e f g h word : Std.U32) (words : List Word)
    (rest : Std.U32 → Std.U32 → Result (Array Std.U32 8#usize))
    (next : ∀ nextE nextA, rest nextE nextA ⦃ result => hashWordsOf result = roundsFrom (position + 1)
      ⟨nextA.bv, a.bv, b.bv, c.bv, nextE.bv, e.bv, f.bv, g.bv⟩ words ⦄) :
    (do
      let index ← first + offset
      let constant ← Array.index_usize sha256_portable.ROUND_CONSTANTS index
      let (nextE, nextA) ← sha256_portable.round (Array.make 8#usize [a, b, c, d, e, f, g, h])
        (core.num.U32.wrapping_add word constant)
      rest nextE nextA) ⦃ result => hashWordsOf result = roundsFrom position
        ⟨a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv⟩ (word.bv :: words) ⦄ := by
  step as ⟨ index, index_is ⟩
  exact one_round index position inside (by omega) a b c d e f g h word words rest next

/-- Eight rounds of the code are the eight rounds of the standard. -/
theorem eight_rounds_spec (first : Std.Usize) (inside : first.val + 8 ≤ 64)
    (words working : Array Std.U32 8#usize) :
    sha256_portable.eight_rounds first words working ⦃ result =>
      hashWordsOf result = roundsFrom first.val (hashWordsOf working) (words.val.map (·.bv)) ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words working
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := eight_words words
  unfold sha256_portable.eight_rounds
  rw [read_known _ _ 0#usize a rfl, read_known _ _ 1#usize b rfl, read_known _ _ 2#usize c rfl,
    read_known _ _ 3#usize d rfl, read_known _ _ 4#usize e rfl, read_known _ _ 5#usize f rfl,
    read_known _ _ 6#usize g rfl, read_known _ _ 7#usize h rfl,
    read_known _ _ 0#usize w0 rfl, read_known _ _ 1#usize w1 rfl, read_known _ _ 2#usize w2 rfl,
    read_known _ _ 3#usize w3 rfl, read_known _ _ 4#usize w4 rfl, read_known _ _ 5#usize w5 rfl,
    read_known _ _ 6#usize w6 rfl, read_known _ _ 7#usize w7 rfl]
  simp only [bind_ok, lift]
  rw [Array.make_val]
  apply one_round first first.val (by omega) rfl; intro e1 a1
  apply one_round_at first 1#usize _ (by omega) (by simp); intro e2 a2
  apply one_round_at first 2#usize _ (by omega) (by simp); intro e3 a3
  apply one_round_at first 3#usize _ (by omega) (by simp); intro e4 a4
  apply one_round_at first 4#usize _ (by omega) (by simp); intro e5 a5
  apply one_round_at first 5#usize _ (by omega) (by simp); intro e6 a6
  apply one_round_at first 6#usize _ (by omega) (by simp); intro e7 a7
  apply one_round_at first 7#usize _ (by omega) (by simp); intro e8 a8
  simp [hashWordsOf, roundsFrom]

/-! ## The schedule -/

/-- The word that follows a list ending with sixteen known words. -/
theorem nextScheduleWord_after (before : List Word) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Word) :
    nextScheduleWord (before ++ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15])
      = smallSigma1 w14 + w9 + smallSigma0 w1 + w0 := by
  have back (distance : Nat) (near : distance ≤ 16) :
      (before ++ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]).getD
        (before.length + 16 - distance) 0
      = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15].getD (16 - distance) 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega
  unfold nextScheduleWord
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  rw [back 2 (by omega), back 7 (by omega), back 15 (by omega), back 16 (by omega)]
  rfl

/-- `count` more words of a schedule, whatever its start. -/
def extended (words : List Word) : Nat → List Word
  | 0 => words
  | count + 1 => extended (words ++ [nextScheduleWord words]) count

/-- One more word: the first of the last sixteen joins what is before them. -/
theorem extended_step (before : List Word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 next : Word) (count : Nat)
    (next_is : next = smallSigma1 w14 + w9 + smallSigma0 w1 + w0) :
    extended (before ++ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) (count + 1)
      = extended ((before ++ [w0])
          ++ [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, next]) count := by
  rw [extended, nextScheduleWord_after, ← next_is]
  simp

theorem extended_eq_schedule (blockWords : List Word) (done more : Nat) :
    extended (schedule blockWords done) more = schedule blockWords (done + more) := by
  induction more generalizing done with
  | zero => rfl
  | succ more induction_hypothesis =>
    have := induction_hypothesis (done + 1)
    rw [schedule] at this
    rw [extended, this]
    congr 1; omega

theorem sixteen_words (values : Array Std.U32 16#usize) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15, values = Array.make 16#usize
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] := by
  have length : values.val.length = 16 := by simp
  match list : values.val, length with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _ =>
    refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- The words of an array, as the specification reads them. -/
def wordsOf {length : Std.Usize} (values : Array Std.U32 length) : List Word := values.val.map (·.bv)

/-- **The ring holds the next sixteen words of the schedule.** -/
theorem next_sixteen_words_spec (before : List Word) (ring : Array Std.U32 16#usize) :
    sha256_portable.next_sixteen_words ring ⦃ result =>
      extended (before ++ wordsOf ring) 16 = (before ++ wordsOf ring) ++ wordsOf result ⦄ := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := sixteen_words ring
  unfold sha256_portable.next_sixteen_words
  rw [read_known _ _ 0#usize w0 rfl, read_known _ _ 1#usize w1 rfl, read_known _ _ 2#usize w2 rfl,
    read_known _ _ 3#usize w3 rfl, read_known _ _ 4#usize w4 rfl, read_known _ _ 5#usize w5 rfl,
    read_known _ _ 6#usize w6 rfl, read_known _ _ 7#usize w7 rfl, read_known _ _ 8#usize w8 rfl,
    read_known _ _ 9#usize w9 rfl, read_known _ _ 10#usize w10 rfl, read_known _ _ 11#usize w11 rfl,
    read_known _ _ 12#usize w12 rfl, read_known _ _ 13#usize w13 rfl, read_known _ _ 14#usize w14 rfl,
    read_known _ _ 15#usize w15 rfl]
  simp only [bind_ok]
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n0 n0_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n1 n1_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n2 n2_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n3 n3_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n4 n4_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n5 n5_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n6 n6_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n7 n7_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n8 n8_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n9 n9_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n10 n10_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n11 n11_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n12 n12_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n13 n13_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n14 n14_is
  apply WP.spec_bind (next_word_spec _ _ _ _); intro n15 n15_is
  simp only [WP.spec_ok, wordsOf, Array.make_val, List.map_cons, List.map_nil]
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 15 n0_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 14 n1_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 13 n2_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 12 n3_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 11 n4_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 10 n5_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 9 n6_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 8 n7_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 7 n8_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 6 n9_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 n10_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4 n11_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 n12_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 n13_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 n14_is).trans ?_
  refine (extended_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 n15_is).trans ?_
  simp [extended]

/-! ## The words of a block -/

/-- One more byte below: the value of the library's little-endian reading. -/
theorem fromLEBytes_cons (byte : BitVec 8) (bytes : List (BitVec 8)) :
    (BitVec.fromLEBytes (byte :: bytes)).toNat = 256 * (BitVec.fromLEBytes bytes).toNat + byte.toNat := by
  have byte_small : byte.toNat < 2 ^ 8 := byte.isLt
  have rest_small := (BitVec.fromLEBytes bytes).isLt
  have length_is : 8 * (byte :: bytes).length = 8 * bytes.length + 8 := by simp; ring
  rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    length_is, Nat.shiftLeft_eq, Nat.pow_add]
  have whole : 256 * (BitVec.fromLEBytes bytes).toNat < 2 ^ (8 * bytes.length) * 2 ^ 8 := by omega
  rw [Nat.mod_eq_of_lt (by nlinarith [Nat.one_le_two_pow (n := 8 * bytes.length)]),
    Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes bytes).toNat) (by omega), Nat.mod_eq_of_lt (by omega), Nat.lor_comm]
  have disjoint := Nat.two_pow_add_eq_or_of_lt byte_small (BitVec.fromLEBytes bytes).toNat
  rw [Nat.mul_comm (BitVec.fromLEBytes bytes).toNat, ← disjoint]

/-- Four bytes, big-endian, in Aeneas's words and in the specification's. -/
theorem word_of_four_bytes (b0 b1 b2 b3 : Std.U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv
      = wordOfBytes [b0.val, b1.val, b2.val, b3.val] := by
  apply BitVec.eq_of_toNat_eq
  have small0 : b0.val < 256 := b0.bv.isLt
  have small1 : b1.val < 256 := b1.bv.isLt
  have small2 : b2.val < 256 := b2.bv.isLt
  have small3 : b3.val < 256 := b3.bv.isLt
  unfold core.num.U32.from_be_bytes wordOfBytes BitVec.fromBEBytes
  rw [BitVec.toNat_cast, BitVec.toNat_cast, Array.make_val]
  have reversed : (List.map U8.bv [b0, b1, b2, b3]).reverse = [b3.bv, b2.bv, b1.bv, b0.bv] := rfl
  rw [reversed, fromLEBytes_cons, fromLEBytes_cons, fromLEBytes_cons, fromLEBytes_cons]
  simp only [BitVec.fromLEBytes, List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat, Nat.zero_mod]
  change 256 * (256 * (256 * (256 * 0 + b0.val) + b1.val) + b2.val) + b3.val = _
  omega

/-- `block_word` reads the four bytes from `first_byte`. -/
theorem block_word_spec (block : Array Std.U8 64#usize) (firstByte : Std.Usize) (inside : firstByte.val + 4 ≤ 64) :
    sha256_portable.block_word block firstByte ⦃ word =>
      word.bv = wordOfBytes (((block.val.map (·.val)).drop firstByte.val).take 4) ⦄ := by
  unfold sha256_portable.block_word
  have length : block.val.length = 64 := by simp
  step as ⟨ b0, b0_is ⟩
  step as ⟨ i1, i1_is ⟩
  step as ⟨ b1, b1_is ⟩
  step as ⟨ i2, i2_is ⟩
  step as ⟨ b2, b2_is ⟩
  step as ⟨ i3, i3_is ⟩
  step as ⟨ b3, b3_is ⟩
  rw [word_of_four_bytes]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro position in_left in_right
    simp only [List.length_cons, List.length_nil] at in_left
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
    rcases (by omega : position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3) with rfl | rfl | rfl | rfl <;>
      simp [b0_is, b1_is, b2_is, b3_is, i1_is, i2_is, i3_is]

theorem pieces_get {α : Type} (size : Nat) (elements : List α) (count position : Nat) (inside : position < count) :
    (pieces size elements count)[position]? = some ((elements.drop (size * position)).take size) := by
  induction count generalizing elements position with
  | zero => omega
  | succ count induction_hypothesis =>
    cases position with
    | zero => simp [pieces]
    | succ position =>
      rw [pieces, List.getElem?_cons_succ, induction_hypothesis _ _ (by omega), List.drop_drop]
      congr 3; ring

/-- **`block_words` gives the sixteen words of the block.** -/
theorem block_words_spec (block : Array Std.U8 64#usize) :
    sha256_portable.block_words block ⦃ ring => wordsOf ring = blockWords (block.val.map (·.val)) ⦄ := by
  unfold sha256_portable.block_words
  apply WP.spec_bind (block_word_spec block 0#usize (by simp)); intro n0 n0_is
  apply WP.spec_bind (block_word_spec block 4#usize (by simp)); intro n1 n1_is
  apply WP.spec_bind (block_word_spec block 8#usize (by simp)); intro n2 n2_is
  apply WP.spec_bind (block_word_spec block 12#usize (by simp)); intro n3 n3_is
  apply WP.spec_bind (block_word_spec block 16#usize (by simp)); intro n4 n4_is
  apply WP.spec_bind (block_word_spec block 20#usize (by simp)); intro n5 n5_is
  apply WP.spec_bind (block_word_spec block 24#usize (by simp)); intro n6 n6_is
  apply WP.spec_bind (block_word_spec block 28#usize (by simp)); intro n7 n7_is
  apply WP.spec_bind (block_word_spec block 32#usize (by simp)); intro n8 n8_is
  apply WP.spec_bind (block_word_spec block 36#usize (by simp)); intro n9 n9_is
  apply WP.spec_bind (block_word_spec block 40#usize (by simp)); intro n10 n10_is
  apply WP.spec_bind (block_word_spec block 44#usize (by simp)); intro n11 n11_is
  apply WP.spec_bind (block_word_spec block 48#usize (by simp)); intro n12 n12_is
  apply WP.spec_bind (block_word_spec block 52#usize (by simp)); intro n13 n13_is
  apply WP.spec_bind (block_word_spec block 56#usize (by simp)); intro n14 n14_is
  apply WP.spec_bind (block_word_spec block 60#usize (by simp)); intro n15 n15_is
  simp only [WP.spec_ok, wordsOf, Array.make_val, List.map_cons, List.map_nil, n0_is, n1_is, n2_is, n3_is,
    n4_is, n5_is, n6_is, n7_is, n8_is, n9_is, n10_is, n11_is, n12_is, n13_is, n14_is, n15_is]
  simp [blockWords, pieces]

/-- Step 4: the working variables added to the hash value. -/
def added (hash words : HashWords) : HashWords :=
  ⟨words.a + hash.a, words.b + hash.b, words.c + hash.c, words.d + hash.d,
   words.e + hash.e, words.f + hash.f, words.g + hash.g, words.h + hash.h⟩

/-- `add_words` adds the eight words. -/
theorem add_words_spec (state working : Array Std.U32 8#usize) :
    sha256_portable.add_words state working ⦃ result =>
      hashWordsOf result = added (hashWordsOf state) (hashWordsOf working) ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words working
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := eight_words state
  unfold sha256_portable.add_words
  rw [read_known _ _ 0#usize s0 rfl, read_known _ _ 1#usize s1 rfl, read_known _ _ 2#usize s2 rfl,
    read_known _ _ 3#usize s3 rfl, read_known _ _ 4#usize s4 rfl, read_known _ _ 5#usize s5 rfl,
    read_known _ _ 6#usize s6 rfl, read_known _ _ 7#usize s7 rfl,
    read_known _ _ 0#usize a rfl, read_known _ _ 1#usize b rfl, read_known _ _ 2#usize c rfl,
    read_known _ _ 3#usize d rfl, read_known _ _ 4#usize e rfl, read_known _ _ 5#usize f rfl,
    read_known _ _ 6#usize g rfl, read_known _ _ 7#usize h rfl]
  simp only [bind_ok, lift, WP.spec_ok]
  rw [hashWordsOf_make, hashWordsOf_make, hashWordsOf_make]
  simp only [added, core.num.U32.wrapping_add_bv_eq]
  rw [BitVec.add_comm s0.bv, BitVec.add_comm s1.bv, BitVec.add_comm s2.bv, BitVec.add_comm s3.bv,
    BitVec.add_comm s4.bv, BitVec.add_comm s5.bv, BitVec.add_comm s6.bv, BitVec.add_comm s7.bv]

theorem roundsFrom_append (first : Nat) (words : HashWords) (front back : List Word)
    (inside : first + front.length ≤ roundConstants.length) :
    roundsFrom first words (front ++ back) = roundsFrom (first + front.length) (roundsFrom first words front) back := by
  induction front generalizing first words with
  | nil => simp [roundsFrom]
  | cons word front induction_hypothesis =>
    simp only [List.length_cons] at inside
    rw [List.cons_append, roundsFrom_cons _ _ _ _ (by omega), roundsFrom_cons _ _ _ _ (by omega),
      induction_hypothesis _ _ (by omega), List.length_cons]
    congr 1; omega

/-- The first eight words of the ring. -/
theorem first_half_spec (ring : Array Std.U32 16#usize) :
    sha256_portable.first_half ring ⦃ half => half.val.map (·.bv) = (wordsOf ring).take 8 ⦄ := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := sixteen_words ring
  unfold sha256_portable.first_half
  rw [read_known _ _ 0#usize w0 rfl, read_known _ _ 1#usize w1 rfl, read_known _ _ 2#usize w2 rfl,
    read_known _ _ 3#usize w3 rfl, read_known _ _ 4#usize w4 rfl, read_known _ _ 5#usize w5 rfl,
    read_known _ _ 6#usize w6 rfl, read_known _ _ 7#usize w7 rfl]
  simp [wordsOf]

/-- The last eight words of the ring. -/
theorem second_half_spec (ring : Array Std.U32 16#usize) :
    sha256_portable.second_half ring ⦃ half => half.val.map (·.bv) = (wordsOf ring).drop 8 ⦄ := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, rfl⟩ := sixteen_words ring
  unfold sha256_portable.second_half
  rw [read_known _ _ 8#usize w8 rfl, read_known _ _ 9#usize w9 rfl, read_known _ _ 10#usize w10 rfl,
    read_known _ _ 11#usize w11 rfl, read_known _ _ 12#usize w12 rfl, read_known _ _ 13#usize w13 rfl,
    read_known _ _ 14#usize w14 rfl, read_known _ _ 15#usize w15 rfl]
  simp [wordsOf]

theorem wordsOf_length (ring : Array Std.U32 16#usize) : (wordsOf ring).length = 16 := by simp [wordsOf]

/-- Eight rounds on the first half of the ring, then eight on the second, are the sixteen rounds. -/
theorem rounds_on_both_halves (first : Nat) (inside : first + 16 ≤ 64) (words : HashWords)
    (ring : Array Std.U32 16#usize) :
    roundsFrom (first + 8) (roundsFrom first words ((wordsOf ring).take 8)) ((wordsOf ring).drop 8)
      = roundsFrom first words (wordsOf ring) := by
  have constants_length : roundConstants.length = 64 := rfl
  have half_length : ((wordsOf ring).take 8).length = 8 := by simp [wordsOf_length]
  conv => rhs; rw [← List.take_append_drop 8 (wordsOf ring)]
  rw [roundsFrom_append _ _ _ _ (by omega), half_length]

/-- Sixteen rounds, on the ring. -/
theorem sixteen_rounds_spec (first : Std.Usize) (inside : first.val + 16 ≤ 64)
    (ring : Array Std.U32 16#usize) (working : Array Std.U32 8#usize) :
    sha256_portable.sixteen_rounds first ring working ⦃ result =>
      hashWordsOf result = roundsFrom first.val (hashWordsOf working) (wordsOf ring) ⦄ := by
  unfold sha256_portable.sixteen_rounds
  apply WP.spec_bind (first_half_spec ring); intro front front_is
  apply WP.spec_bind (eight_rounds_spec first (by omega) front working); intro halfway halfway_is
  step as ⟨ second, second_is ⟩
  apply WP.spec_bind (second_half_spec ring); intro back back_is
  have second_value : second.val = first.val + 8 := second_is
  apply WP.spec_mono (eight_rounds_spec second (by omega) back halfway)
  intro result result_is
  rw [result_is, halfway_is, front_is, back_is, second_value, rounds_on_both_halves _ inside]

/-- The four rings of a block are its whole schedule, and the 64 rounds go through them in order. -/
theorem rounds_on_four_rings (ring0 ring1 ring2 ring3 : Array Std.U32 16#usize) (words : HashWords)
    (ring1_is : extended (wordsOf ring0) 16 = wordsOf ring0 ++ wordsOf ring1)
    (ring2_is : extended (wordsOf ring0 ++ wordsOf ring1) 16 = wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2)
    (ring3_is : extended (wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2) 16
      = wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2 ++ wordsOf ring3) :
    rounds words (schedule (wordsOf ring0) 48)
      = roundsFrom 48 (roundsFrom 32 (roundsFrom 16 (roundsFrom 0 words (wordsOf ring0)) (wordsOf ring1))
          (wordsOf ring2)) (wordsOf ring3) := by
  have whole_schedule : schedule (wordsOf ring0) 48
      = wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2 ++ wordsOf ring3 := by
    rw [← extended_eq_schedule _ 32 16, ← extended_eq_schedule _ 16 16, ← extended_eq_schedule _ 0 16,
      schedule, ring1_is, ring2_is, ring3_is]
  have constants_length : roundConstants.length = 64 := rfl
  change roundsFrom 0 _ _ = _
  rw [whole_schedule, roundsFrom_append _ _ _ _ (by simp [wordsOf_length, constants_length]),
    roundsFrom_append _ _ _ _ (by simp [wordsOf_length, constants_length]),
    roundsFrom_append _ _ _ _ (by simp [wordsOf_length, constants_length])]
  simp only [List.length_append, wordsOf_length, Nat.zero_add, Nat.reduceAdd]

/-- Three times the next sixteen words, from the words of a block. -/
theorem compression_of_rings (state result working : Array Std.U32 8#usize) (block : List Nat)
    (ring0 ring1 ring2 ring3 : Array Std.U32 16#usize) (ring0_is : wordsOf ring0 = blockWords block)
    (ring1_is : extended ([] ++ wordsOf ring0) 16 = [] ++ wordsOf ring0 ++ wordsOf ring1)
    (ring2_is : extended (wordsOf ring0 ++ wordsOf ring1) 16 = wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2)
    (ring3_is : extended (wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2) 16
      = wordsOf ring0 ++ wordsOf ring1 ++ wordsOf ring2 ++ wordsOf ring3)
    (working_is : hashWordsOf working
      = roundsFrom 48 (roundsFrom 32 (roundsFrom 16 (roundsFrom 0 (hashWordsOf state) (wordsOf ring0))
          (wordsOf ring1)) (wordsOf ring2)) (wordsOf ring3))
    (result_is : hashWordsOf result = added (hashWordsOf state) (hashWordsOf working)) :
    hashWordsOf result = compress (hashWordsOf state) (blockWords block) := by
  rw [result_is, compress, ← ring0_is, rounds_on_four_rings ring0 ring1 ring2 ring3 _ ring1_is ring2_is ring3_is,
    ← working_is]
  rfl

/-- **`compress_block` computes the compression of FIPS 180-4** for every state and every block. -/
theorem compress_block_spec (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    sha256_portable.compress_block state block ⦃ result =>
      hashWordsOf result = compress (hashWordsOf state) (blockWords (block.val.map (·.val))) ⦄ := by
  unfold sha256_portable.compress_block
  apply WP.spec_bind (block_words_spec block); intro ring0 ring0_is
  apply WP.spec_bind (sixteen_rounds_spec 0#usize (by simp) ring0 state); intro working0 working0_is
  apply WP.spec_bind (next_sixteen_words_spec [] ring0); intro ring1 ring1_is
  apply WP.spec_bind (sixteen_rounds_spec 16#usize (by simp) ring1 working0); intro working1 working1_is
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf ring0) ring1); intro ring2 ring2_is
  apply WP.spec_bind (sixteen_rounds_spec 32#usize (by simp) ring2 working1); intro working2 working2_is
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf ring0 ++ wordsOf ring1) ring2); intro ring3 ring3_is
  apply WP.spec_bind (sixteen_rounds_spec 48#usize (by simp) ring3 working2); intro working3 working3_is
  apply WP.spec_mono (add_words_spec state working3); intro result result_is
  rw [working2_is, working1_is, working0_is] at working3_is
  exact compression_of_rings state result working3 _ ring0 ring1 ring2 ring3 ring0_is ring1_is ring2_is ring3_is
    working3_is result_is

/-! ## Two blocks at once -/

/-- Any array of two is made of its two elements. -/
theorem two_elements {element : Type} (values : Array element 2#usize) :
    ∃ first second, values = Array.make 2#usize [first, second] := by
  have length : values.val.length = 2 := by simp
  match list : values.val, length with
  | [first, second], _ =>
    refine ⟨first, second, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- Reading one of two elements. -/
theorem read_first {element : Type} (first second : element) :
    Array.index_usize (Array.make 2#usize [first, second]) 0#usize = ok first := by
  simp [Array.index_usize, Array.make]

theorem read_second {element : Type} (first second : element) :
    Array.index_usize (Array.make 2#usize [first, second]) 1#usize = ok second := by
  simp [Array.index_usize, Array.make]

/-- Sixteen rounds of two blocks: each block has its own. -/
theorem sixteen_rounds_of_both_spec (first : Std.Usize) (inside : first.val + 16 ≤ 64)
    (ringA ringB : Array Std.U32 16#usize) (workingA workingB : Array Std.U32 8#usize) :
    sha256_portable.sixteen_rounds_of_both first (Array.make 2#usize [ringA, ringB])
      (Array.make 2#usize [workingA, workingB]) ⦃ result => ∃ resultA resultB,
        result = Array.make 2#usize [resultA, resultB] ∧
        hashWordsOf resultA = roundsFrom first.val (hashWordsOf workingA) (wordsOf ringA) ∧
        hashWordsOf resultB = roundsFrom first.val (hashWordsOf workingB) (wordsOf ringB) ⦄ := by
  unfold sha256_portable.sixteen_rounds_of_both
  simp only [read_first, read_second, bind_ok]
  apply WP.spec_bind (first_half_spec ringA); intro frontA frontA_is
  apply WP.spec_bind (eight_rounds_spec first (by omega) frontA workingA); intro halfwayA halfwayA_is
  apply WP.spec_bind (first_half_spec ringB); intro frontB frontB_is
  apply WP.spec_bind (eight_rounds_spec first (by omega) frontB workingB); intro halfwayB halfwayB_is
  step as ⟨ second, second_is ⟩
  have second_value : second.val = first.val + 8 := second_is
  apply WP.spec_bind (second_half_spec ringA); intro backA backA_is
  apply WP.spec_bind (eight_rounds_spec second (by omega) backA halfwayA); intro resultA resultA_is
  apply WP.spec_bind (second_half_spec ringB); intro backB backB_is
  apply WP.spec_bind (eight_rounds_spec second (by omega) backB halfwayB); intro resultB resultB_is
  simp only [WP.spec_ok]
  refine ⟨resultA, resultB, rfl, ?_, ?_⟩
  · rw [resultA_is, halfwayA_is, frontA_is, backA_is, second_value, rounds_on_both_halves _ inside]
  · rw [resultB_is, halfwayB_is, frontB_is, backB_is, second_value, rounds_on_both_halves _ inside]

/-- **`compress_two_blocks` compresses each block into its own state**, as `compress_block` does. -/
theorem compress_two_blocks_spec (stateA stateB : Array Std.U32 8#usize) (blockA blockB : Array Std.U8 64#usize) :
    sha256_portable.compress_two_blocks (Array.make 2#usize [stateA, stateB])
      (Array.make 2#usize [blockA, blockB]) ⦃ result => ∃ resultA resultB,
        result = Array.make 2#usize [resultA, resultB] ∧
        hashWordsOf resultA = compress (hashWordsOf stateA) (blockWords (blockA.val.map (·.val))) ∧
        hashWordsOf resultB = compress (hashWordsOf stateB) (blockWords (blockB.val.map (·.val))) ⦄ := by
  unfold sha256_portable.compress_two_blocks
  simp only [read_first, read_second, bind_ok]
  apply WP.spec_bind (block_words_spec blockA); intro a0 a0_is
  apply WP.spec_bind (block_words_spec blockB); intro b0 b0_is
  apply WP.spec_bind (sixteen_rounds_of_both_spec 0#usize (by simp) a0 b0 stateA stateB)
  rintro _ ⟨wa0, wb0, rfl, wa0_is, wb0_is⟩
  apply WP.spec_bind (next_sixteen_words_spec [] a0); intro a1 a1_is
  apply WP.spec_bind (next_sixteen_words_spec [] b0); intro b1 b1_is
  apply WP.spec_bind (sixteen_rounds_of_both_spec 16#usize (by simp) a1 b1 wa0 wb0)
  rintro _ ⟨wa1, wb1, rfl, wa1_is, wb1_is⟩
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf a0) a1); intro a2 a2_is
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf b0) b1); intro b2 b2_is
  apply WP.spec_bind (sixteen_rounds_of_both_spec 32#usize (by simp) a2 b2 wa1 wb1)
  rintro _ ⟨wa2, wb2, rfl, wa2_is, wb2_is⟩
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf a0 ++ wordsOf a1) a2); intro a3 a3_is
  apply WP.spec_bind (next_sixteen_words_spec (wordsOf b0 ++ wordsOf b1) b2); intro b3 b3_is
  apply WP.spec_bind (sixteen_rounds_of_both_spec 48#usize (by simp) a3 b3 wa2 wb2)
  rintro _ ⟨wa3, wb3, rfl, wa3_is, wb3_is⟩
  simp only [read_first, read_second, bind_ok]
  apply WP.spec_bind (add_words_spec stateA wa3); intro resultA resultA_is
  apply WP.spec_bind (add_words_spec stateB wb3); intro resultB resultB_is
  rw [wa2_is, wa1_is, wa0_is] at wa3_is
  rw [wb2_is, wb1_is, wb0_is] at wb3_is
  simp only [WP.spec_ok]
  exact ⟨resultA, resultB, rfl,
    compression_of_rings stateA resultA wa3 _ a0 a1 a2 a3 a0_is a1_is a2_is a3_is wa3_is resultA_is,
    compression_of_rings stateB resultB wb3 _ b0 b1 b2 b3 b0_is b1_is b2_is b3_is wb3_is resultB_is⟩

end ShrincsProofs.Rust.Sha256
