/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The end of a block after its first five words, eight blocks at once: the values that straddle the words, the padding,
and the output of the whole block. Functions of `src/avx2_hashes.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Groups

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.RoundsByNumber
  ShrincsProofs.Rust.Bytes
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Groups
  ShrincsProofs.Rust.Avx2Values
open ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies

namespace ShrincsProofs.Rust.Avx2Tails

open bitcoin2050_shrincs

/-- A word of the values, the values one after the other. -/
def valueWord {count : Std.Usize} (values : Array (Array Avx2.Register 4#usize) count) (word place : Nat) : Word :=
  Avx2.dword (registerAt (values.val.getD (word / 4) (Array.repeat 4#usize 0)) (word % 4)) place

/-- The sixteen bits before a word of the values: the low half of the word before, or the high half of the index. -/
def bitsBefore {count : Std.Usize} (index : Avx2.Register) (values : Array (Array Avx2.Register 4#usize) count)
    (place : Nat) : Nat → BitVec 16
  | 0 => highHalf (Avx2.dword index place)
  | word + 1 => lowHalf (valueWord values word place)

/-- The eleven words of a block after its first five: the sixteen bits of the index that are left, the values, the bit
1, zeros, and the length in bits of the seed's block, the address and the values. -/
def tailWord {count : Std.Usize} (index : Avx2.Register) (values : Array (Array Avx2.Register 4#usize) count)
    (word place : Nat) : Word :=
  if word < 4 * count.val then halvesJoined (bitsBefore index values place word)
    (highHalf (valueWord values word place))
  else if word = 4 * count.val then halvesJoined (bitsBefore index values place word) 0x8000
  else if word = 10 then BitVec.ofNat 32 (8 * (64 + 22 + 16 * count.val)) else 0

theorem value_read {count : Std.Usize} (values : Array (Array Avx2.Register 4#usize) count) (index : Std.Usize)
    (inside : index.val < count.val) :
    Array.index_usize values index = ok (values.val.getD index.val (Array.repeat 4#usize 0)) := by
  have there : values.val[index.val]? = some (values.val[index.val]'(by simpa using inside)) :=
    List.getElem?_eq_getElem _
  rw [List.getD_eq_getElem?_getD, there]
  simp only [Array.index_usize, Array.getElem?_Usize_eq, there, Option.getD_some]

theorem taken_away {first second rest : Std.Usize} (smaller : second.val ≤ first.val)
    (rest_is : first.val - second.val = rest.val) :
    (first - second : Result Std.Usize) = ok rest := by
  obtain ⟨value, value_is, value_number⟩ := value_of_spec (Usize.sub_spec (x := first) (y := second) smaller)
  rw [value_is, UScalar.eq_of_val_eq (show value.val = rest.val by omega)]

theorem tail_words_count : avx2_hashes.TAIL_WORDS = ok 11#usize := by
  have head : avx2_hashes.HEAD_WORDS = 5#usize := by simp only [global_simps]
  unfold avx2_hashes.TAIL_WORDS
  rw [block_words, bind_ok, head]
  exact taken_away (by decide) rfl

theorem low_half_of_high (word : Word) : lowHalf (word >>> 16) = highHalf word := by
  simp only [lowHalf, highHalf]; bv_decide

theorem tail_words_loop_spec {count : Std.Usize} (index : Avx2.Register) (many : Std.Usize)
    (values : Array (Array Avx2.Register 4#usize) count) (tail : Array Avx2.Register 11#usize) (before : Avx2.Register)
    (many_is : many.val = 4 * count.val) (some_places : many.val ≤ 9)
    (before_is : ∀ place, place < 8 → lowHalf (Avx2.dword before place) = bitsBefore index values place 0) :
    avx2_hashes.tail_words_loop many values tail before 0#usize ⦃ last =>
      (∀ word, word < 11 → if word < many.val
        then Each (registerAt last.1 word) fun place =>
          halvesJoined (bitsBefore index values place word) (highHalf (valueWord values word place))
        else registerAt last.1 word = registerAt tail word) ∧
      ∀ place, place < 8 → lowHalf (Avx2.dword last.2 place) = bitsBefore index values place many.val ⦄ := by
  unfold avx2_hashes.tail_words_loop
  apply loop.spec_decr_nat (fun current => many.val - current.2.2.val)
    (fun current => current.2.2.val ≤ many.val ∧
      (∀ word, word < 11 → if word < current.2.2.val
        then Each (registerAt current.1 word) fun place =>
          halvesJoined (bitsBefore index values place word) (highHalf (valueWord values word place))
        else registerAt current.1 word = registerAt tail word) ∧
      ∀ place, place < 8 → lowHalf (Avx2.dword current.2.1 place) = bitsBefore index values place current.2.2.val)
  · rintro ⟨words, before, word⟩ ⟨small, words_are, before_is⟩
    dsimp only at small words_are before_is ⊢
    unfold avx2_hashes.tail_words_loop.body
    by_cases more : word.val < many.val
    · have below : word < many := by scalar_tac
      simp only [below, ite_true]
      have four : avx2_vectors.WORDS_PER_VALUE = 4#usize := by simp only [global_simps]
      obtain ⟨value, value_is, value_number⟩ := value_of_spec (Usize.div_spec (x := word) (y := 4#usize) (by simp))
      obtain ⟨inner, inner_is, inner_number⟩ := value_of_spec (Usize.rem_spec (x := word) (y := 4#usize) (by simp))
      have value_number : value.val = word.val / 4 := value_number
      have inner_number : inner.val = word.val % 4 := inner_number
      have inner_small : inner.val < (4#usize).val := by show _ < 4; omega
      simp only [four, value_is, inner_is, bind_ok, value_read values value (by omega),
        register_read _ inner inner_small]
      apply WP.spec_bind (straddling_each _ _)
      intro joined joined_is
      obtain ⟨written, written_is, written_at⟩ := register_written words word joined (by show _ < 11; omega)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := word) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = word.val + 1 := next_value
      simp only [written_is, next_is, bind_ok, WP.spec_ok]
      rw [next_value]
      refine ⟨⟨by omega, fun other inside => ?_, fun place inside => ?_⟩, by omega⟩
      · rw [written_at other inside]
        by_cases same : other = word.val
        · subst same
          simp only [Nat.lt_succ_self, ite_true]
          intro place inside
          rw [joined_is place inside]
          dsimp only
          rw [before_is place inside, valueWord, value_number, inner_number]
        · have known := words_are other inside
          simp only [same, ite_false]
          by_cases earlier : other < word.val
          · rw [ite_eq_left (by omega)]; rwa [ite_eq_left earlier] at known
          · rw [ite_eq_right (by omega)]; rwa [ite_eq_right earlier] at known
      · rw [bitsBefore, valueWord, value_number, inner_number]
    · have past : ¬ word < many := by scalar_tac
      simp only [past, ite_false, WP.spec_ok]
      have all : word.val = many.val := by omega
      rw [all] at words_are before_is
      exact ⟨words_are, before_is⟩
  · refine ⟨Nat.zero_le _, fun word inside => ?_, before_is⟩
    rw [ite_eq_right (by simp)]

theorem length_in_bits_spec (count : Std.Usize) (few : count.val ≤ 2) :
    avx2_hashes.length_in_bits count ⦃ bits => bits.bv = BitVec.ofNat 32 (8 * (64 + 22 + 16 * count.val)) ⦄ := by
  have cases : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize := by scalar_tac
  unfold avx2_hashes.length_in_bits
  simp only [global_simps]
  rcases cases with rfl | rfl | rfl <;> step*

theorem tail_words_spec {count : Std.Usize} (index : Avx2.Register) (values : Array (Array Avx2.Register 4#usize) count)
    (few : count.val ≤ 2) :
    avx2_hashes.tail_words index values ⦃ tail => ∀ word, word < 11 →
      Each (registerAt tail word) (tailWord index values word) ⦄ := by
  have four : avx2_vectors.WORDS_PER_VALUE = 4#usize := by simp only [global_simps]
  obtain ⟨many, many_is, many_value⟩ := value_of_spec (Usize.mul_spec (x := count) (y := 4#usize) (by scalar_tac))
  have many_value : many.val = 4 * count.val := by rw [many_value]; exact Nat.mul_comm _ _
  obtain ⟨two, two_is, two_value⟩ := value_of_spec (Usize.add_spec (x := many) (y := 2#usize) (by scalar_tac))
  have two_value : two.val = many.val + 2 := two_value
  have last_word : (11#usize - 1#usize : Result Std.Usize) = ok 10#usize := taken_away (by decide) rfl
  have fits : two ≤ 11#usize := by scalar_tac
  unfold avx2_hashes.tail_words
  simp only [four, many_is, two_is, tail_words_count, bind_ok, fits, massert, ite_true, last_word]
  apply WP.spec_bind zero_each; intro empty empty_is
  apply WP.spec_bind (high_halves_each index); intro before before_is
  apply WP.spec_bind (tail_words_loop_spec index many values _ before many_value (by omega) fun place inside => by
    rw [before_is place inside]; exact low_half_of_high _)
  rintro ⟨words, before⟩ ⟨words_are, before_is⟩
  dsimp only at words_are before_is ⊢
  apply WP.spec_bind (repeated_each _); intro padding padding_is
  apply WP.spec_bind (straddling_each _ _); intro ending ending_is
  obtain ⟨ended, ended_is, ended_at⟩ := register_written words many ending (by show _ < 11; omega)
  simp only [ended_is, bind_ok]
  apply WP.spec_bind (length_in_bits_spec count few); intro bits bits_are
  apply WP.spec_bind (repeated_each _); intro length length_is
  obtain ⟨last, last_is, last_at⟩ := register_written ended 10#usize length (by decide)
  rw [last_is, WP.spec_ok]
  intro word inside place small
  have ten : (10#usize).val = 10 := rfl
  rw [last_at word inside, ten, ended_at word inside]
  have known := words_are word inside
  unfold tailWord
  by_cases is_last : word = 10
  · rw [ite_eq_left is_last, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left is_last,
      length_is place small]
    exact bits_are
  rw [ite_eq_right is_last]
  by_cases is_padding : word = many.val
  · rw [ite_eq_left is_padding, ite_eq_right (by omega), ite_eq_left (by omega), ending_is place small]
    dsimp only
    rw [before_is place small, padding_is place small, is_padding]
    simp only [avx2_hashes.PADDING_START]
    rfl
  rw [ite_eq_right is_padding]
  by_cases is_value : word < many.val
  · rw [ite_eq_left is_value] at known
    rw [ite_eq_left (by omega)]
    exact known place small
  · rw [ite_eq_right is_value] at known
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right is_last, known]
    have all : registerAt (Array.repeat 11#usize empty) word = empty := by
      rw [registerAt, Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      rw [ite_eq_left (show word < (11#usize).val from inside)]; rfl
    rw [all, empty_is place small]

/-- The words from `first` on that are still in the array, each at its number modulo 16. -/
def Held (block : Nat → List Word) (first count : Nat) (words : Array Avx2.Register 16#usize) : Prop :=
  ∀ t, first ≤ t → t < count → count ≤ t + 16 → Scheduled block t (registerAt words (t % 16))

theorem one_held_word {answer : Type} {block : Nat → List Word} {words : Array Avx2.Register 16#usize}
    {first count : Nat} {index : Std.Usize} {part seven two : Avx2.Register}
    {rest : Array Avx2.Register 16#usize → Result answer} {post : answer → Prop}
    (sixteen : ∀ place, (block place).length = 16) (held : Held block first count words)
    (bounds : 16 ≤ count ∧ count < 64 ∧ index.val = count % 16)
    (part_is : Each part fun place => wordAt (block place) (count - 16) + smallSigma0
      (wordAt (block place) (count - 15)))
    (seven_is : Scheduled block (count - 7) seven) (two_is : Scheduled block (count - 2) two)
    (next : ∀ words, Held block first (count + 1) words → rest words ⦃ post ⦄) :
    (do
      let word ← avx2_hashes.next_word part seven two
      let words ← Array.update words index word
      rest words) ⦃ post ⦄ := by
  apply WP.spec_bind (next_word_spec block count bounds.1 bounds.2.1 sixteen part seven two part_is seven_is two_is)
  intro word word_is
  obtain ⟨written, written_is, written_at⟩ := register_written words index word (by show _ < 16; omega)
  rw [written_is, bind_ok]
  refine next written fun t from_first before kept => ?_
  rw [written_at _ (show t % 16 < 16 from Nat.mod_lt _ (by decide))]
  by_cases last : t = count
  · rw [ite_eq_left (by omega), last]; exact word_is
  · rw [ite_eq_right (by omega)]; exact held t from_first (by omega) (by omega)

theorem words_after_head (words : Array Avx2.Register 16#usize) (tail : Array Avx2.Register 11#usize) :
    ∃ lent give_back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice core.core_arch.x86.__m256i)) words { start :=
          avx2_hashes.HEAD_WORDS }
        = ok (lent, give_back) ∧
      core.slice.Slice.copy_from_slice core.core_arch.x86.__m256i.Insts.CoreMarkerCopy lent (Array.to_slice tail)
        = ok (Array.to_slice tail) ∧
      ∀ word, word < 11 → registerAt (give_back (Array.to_slice tail)) (5 + word) = registerAt tail word := by
  have head : avx2_hashes.HEAD_WORDS = 5#usize := by simp only [global_simps]
  have five : (5#usize).val = 5 := rfl
  have sixteen : words.val.length = 16 := by simp
  have eleven : tail.val.length = 11 := by simp
  have bounds : (5#usize).val ≤ (Array.to_slice words).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [head, core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, bounds,
    ite_true, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, fun word inside => ?_⟩
  · have lengths : (Slice.drop (Array.to_slice words) 5#usize).len = (Array.to_slice tail).len := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len_val, Array.to_slice, Slice.length, Slice.drop]
    rw [core.slice.Slice.copy_from_slice, ite_eq_left lengths]
  · rw [registerAt, registerAt, Array.from_slice_val]
    · simp [Array.to_slice, List.setSlice!, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.take_of_length_le (by omega)]
      simp
    · simp [Array.to_slice]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **Eight blocks that begin with the five words of a group**: the output of each, when its eleven other words are
those of its index and its values. -/
theorem group_hash_spec {count : Std.Usize} (self : avx2_hashes.Group) (index : Avx2.Register)
    (values : Array (Array Avx2.Register 4#usize) count) (few : count.val ≤ 2) (start : Nat → HashWords)
    (block : Nat → List Word) (sixteen : ∀ place, (block place).length = 16) (good : GroupOf start block self)
    (tail_is : ∀ place, place < 8 → ∀ word,
      word < 11 → wordAt (block place) (5 + word) = tailWord index values word place) :
    avx2_hashes.Group.hash self index values ⦃ outputs => ∀ place, place < 8 →
      valueAt outputs place = (digestBytes (compress (start place) (block place))).take 16 ⦄ := by
  unfold avx2_hashes.Group.hash
  simp only [block_words, bind_ok]
  apply WP.spec_bind (tail_words_spec index values few); intro tail tail_words
  apply WP.spec_bind zero_each; intro empty _
  obtain ⟨lent, give_back, lent_is, copied_is, words_are⟩ := words_after_head (Array.repeat 16#usize empty) tail
  simp only [lent_is, copied_is, bind_ok, lift, uncurry_apply_pair]
  generalize give_back (Array.to_slice tail) = words at words_are ⊢
  have held : Held block 5 16 words := by
    intro t after before _ place small
    obtain ⟨word, rfl⟩ := Nat.exists_eq_add_of_le after
    rw [Nat.mod_eq_of_lt before, words_are word (by omega), tail_words word (by omega) place small]
    exact (tail_is place small word (by omega)).symm
  have at_ (t : Nat) (after : 5 ≤ t) (before : t < 16) : Scheduled block t (registerAt words t) := by
    have known := held t after before (by omega)
    rwa [Nat.mod_eq_of_lt before] at known
  have done := good.after_five
  refine one_round done (at_ 5 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 6 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 7 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 8 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 9 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 10 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 11 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 12 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 13 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 14 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  refine one_round done (at_ 15 (by decide) (by decide)) (by decide) (by scalar_tac) (by
    decide) ?_; clear done; intro state done
  have four (place : Std.Usize) (inside : place.val < (4#usize).val) :=
    register_read self.parts_of_words_16_to_19 place inside
  have read (words : Array Avx2.Register 16#usize) (place : Std.Usize) (inside : place.val < (16#usize).val) :=
    register_read words place inside
  rw [four 0#usize (by decide), bind_ok, four 1#usize (by decide), bind_ok, four 2#usize (by decide), bind_ok,
    four 3#usize (by decide), bind_ok]
  refine one_held_word sixteen held (by decide) (good.parts 0 (by decide)) (at_ 9 (by decide) (by decide))
    (at_ 14 (by decide) (by decide)) fun words held17 => ?_
  rw [read words 10#usize (by decide), bind_ok, read words 15#usize (by decide), bind_ok]
  refine one_held_word sixteen held17 (by decide) (good.parts 1 (by decide))
    (held17 10 (by decide) (by decide) (by decide))
    (held17 15 (by decide) (by decide) (by decide)) fun words held18 => ?_
  rw [read words 11#usize (by decide), bind_ok, read words 0#usize (by decide), bind_ok]
  refine one_held_word sixteen held18 (by decide) (good.parts 2 (by decide))
    (held18 11 (by decide) (by decide) (by decide))
    (held18 16 (by decide) (by decide) (by decide)) fun words held19 => ?_
  rw [read words 12#usize (by decide), bind_ok, read words 1#usize (by decide), bind_ok]
  refine one_held_word sixteen held19 (by decide) (good.parts 3 (by decide))
    (held19 12 (by decide) (by decide) (by decide))
    (held19 17 (by decide) (by decide) (by decide)) fun words held20 => ?_
  obtain ⟨all, all_is, all_at⟩ := register_written words 4#usize self.word_4 (by decide)
  rw [all_is, bind_ok]
  have rolled : Rolled block 20 all := by
    intro t before kept
    rw [all_at _ (show t % 16 < 16 from Nat.mod_lt _ (by decide))]
    by_cases fourth : t = 4
    · rw [ite_eq_left (by rw [fourth]; rfl), fourth]; exact good.word_4
    · rw [ite_eq_right (by show ¬ t % 16 = 4; omega)]; exact held20 t (by omega) before kept
  clear held held17 held18 held19 held20 at_ all_at all_is words_are four read
  clear words
  rename' all => words
  iterate 12
    refine one_word sixteen rolled rfl (by clear rolled done; scalar_tac) ?_
    clear rolled
    intro words rolled
  iterate 16
    refine one_rolled_round _ rolled done (by clear rolled done; scalar_tac) ?_
    clear done
    intro state done
  exact finish_from_round_32_spec start block sixteen self.start state words good.start_is rolled done

end ShrincsProofs.Rust.Avx2Tails
