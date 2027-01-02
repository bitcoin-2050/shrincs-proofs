/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Numbers and their bytes, the first byte the most significant as in a message, or the lowest as in a load of the processor.
-/
import ShrincsProofs.Rust.Sha256
import ShrincsProofs.Spec.Sha256Lemmas

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Sha256

namespace ShrincsProofs.Rust.Bytes

theorem append_value {high low : Nat} (first : BitVec high) (second : BitVec low) :
    (first ++ second).toNat = first.toNat * 2 ^ low + second.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt second.isLt, Nat.shiftLeft_eq]

theorem bigEndian_four (value : Nat) (small : value < 2 ^ 32) :
    bigEndian 4 value = [value / 2 ^ 24, value / 2 ^ 16 % 256, value / 2 ^ 8 % 256, value % 256] := by
  simp [bigEndian, List.range, List.range.loop]
  omega

theorem words_of_bytes (word : Word) : wordOfBytes (bigEndian 4 word.toNat) = word := by
  apply BitVec.eq_of_toNat_eq
  have small := word.isLt
  rw [bigEndian_four _ small, wordOfBytes]
  simp only [List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat]
  omega

theorem bigEndian_of_bytes (b0 b1 b2 b3 : Nat) (small0 : b0 < 256) (small1 : b1 < 256) (small2 : b2 < 256)
    (small3 : b3 < 256) : bigEndian 4 (b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3) = [b0, b1, b2, b3] := by
  rw [bigEndian_four _ (by omega)]
  simp only [List.cons.injEq, and_true]
  omega

theorem bigEndian_two (value : Nat) : bigEndian 2 value = [value / 256 % 256, value % 256] := by
  simp [bigEndian, List.range, List.range.loop]

/-- A word is its high half, then its low one. -/
theorem bigEndian_halves (high low : Nat) (low_small : low < 2 ^ 16) (high_small : high < 2 ^ 16) :
    bigEndian 4 (high * 2 ^ 16 + low) = bigEndian 2 high ++ bigEndian 2 low := by
  rw [bigEndian_four _ (by omega), bigEndian_two, bigEndian_two]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  omega

/-- The length on eight bytes, when four are enough. -/
theorem bigEndian_eight (value : Nat) (small : value < 2 ^ 32) :
    bigEndian 8 value = List.replicate 4 0 ++ bigEndian 4 value := by
  simp [bigEndian, List.range, List.range.loop]
  omega

theorem fromLEBytes_value (bytes : List (BitVec 8)) :
    (BitVec.fromLEBytes bytes).toNat = bytes.foldr (fun byte rest => 256 * rest + byte.toNat) 0 := by
  induction bytes with
  | nil => rfl
  | cons byte bytes induction_hypothesis => rw [fromLEBytes_cons, induction_hypothesis]; rfl

/-- The number that sixteen bytes make, the first one in the lowest place. -/
theorem sixteen_bytes_value (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Std.U8) :
    (core.num.U128.from_le_bytes (Array.make 16#usize
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])).val
      = b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * (b4.val + 256 * (b5.val + 256 * (b6.val
        + 256 * (b7.val + 256 * (b8.val + 256 * (b9.val + 256 * (b10.val + 256 * (b11.val + 256 * (b12.val
        + 256 * (b13.val + 256 * (b14.val + 256 * b15.val)))))))))))))) := by
  have number (value : Array Std.U8 16#usize) : (core.num.U128.from_le_bytes value).val
      = value.val.foldr (fun byte rest => 256 * rest + byte.val) 0 := by
    have same := fromLEBytes_value (value.val.map U8.bv)
    rw [List.foldr_map] at same
    refine Eq.trans ?_ same
    exact BitVec.toNat_cast (show 8 * (value.val.map U8.bv).length = 128 by simp) _
  rw [number]
  simp only [Array.make_val, List.foldr_cons, List.foldr_nil]
  omega

theorem sixteen_values (value : Array Std.U8 16#usize) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, value = Array.make 16#usize
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  have length : value.val.length = 16 := by simp
  match list : value.val, length with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- The sixteen bytes of a number, from the lowest. -/
theorem bytes_of_128_bits (value : BitVec 128) :
    value.toLEBytes.map BitVec.toNat = (List.range 16).map fun place => value.toNat / 2 ^ (8 * place) % 2 ^ 8 := by
  simp [BitVec.toLEBytes, List.range, List.range.loop, Nat.shiftRight_eq_div_pow]
  have small := value.isLt
  omega

/-- A word made of two halves. -/
def halvesJoined (high low : BitVec 16) : Word := high ++ low

/-- The high half of a word. -/
def highHalf (word : Word) : BitVec 16 := word.extractLsb' 16 16

/-- The low half of a word. -/
def lowHalf (word : Word) : BitVec 16 := word.extractLsb' 0 16

/-- The bytes of some words, in the order of a message. -/
def wordBytes (words : List Word) : List Nat := words.flatMap fun word => bigEndian 4 word.toNat

theorem wordBytes_cons (word : Word) (words : List Word) :
    wordBytes (word :: words) = bigEndian 4 word.toNat ++ wordBytes words := rfl

theorem wordBytes_append (first second : List Word) : wordBytes (first ++ second) = wordBytes first ++ wordBytes second :=
  List.flatMap_append

/-- The bytes of a word, from its two halves. -/
theorem bytes_of_halves (word : Word) :
    bigEndian 4 word.toNat = bigEndian 2 (highHalf word).toNat ++ bigEndian 2 (lowHalf word).toNat := by
  have small := word.isLt
  have high : (highHalf word).toNat = word.toNat / 2 ^ 16 := by
    rw [highHalf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have low : (lowHalf word).toNat = word.toNat % 2 ^ 16 := by rw [lowHalf, BitVec.extractLsb'_toNat]; rfl
  rw [← bigEndian_halves _ _ (lowHalf word).isLt (highHalf word).isLt, high, low]
  congr 1
  omega

theorem bytes_of_joined (high low : BitVec 16) :
    bigEndian 4 (halvesJoined high low).toNat = bigEndian 2 high.toNat ++ bigEndian 2 low.toNat := by
  rw [halvesJoined, append_value, bigEndian_halves _ _ low.isLt high.isLt]

/-- Sixteen words, from the bytes of a block that is made of them. -/
theorem words_of_wordBytes (words : List Word) (sixteen : words.length = 16) : blockWords (wordBytes words) = words := by
  have step (count : Nat) (some_words : List Word) (length : some_words.length = count) :
      (pieces 4 (wordBytes some_words) count).map wordOfBytes = some_words := by
    induction count generalizing some_words with
    | zero => rw [List.length_eq_zero_iff.mp length]; rfl
    | succ count induction_hypothesis =>
      cases some_words with
      | nil => simp at length
      | cons word others =>
        rw [wordBytes_cons, pieces, List.take_left' (bigEndian_length 4 _), List.drop_left' (bigEndian_length 4 _),
          List.map_cons, words_of_bytes, induction_hypothesis others (by simpa using length)]
  exact step 16 words sixteen

end ShrincsProofs.Rust.Bytes
