/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from one state, eight at once: how the blocks are read into registers, and where each output is written.
Functions of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Rounds
import ShrincsProofs.Rust.HashedBlocks

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Values
open ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.HashedBlocks
  ShrincsProofs.Rust.TweakableHashes

namespace ShrincsProofs.Rust.Avx2Blocks

open bitcoin2050_shrincs

/-! ## The sixteen words of eight blocks -/

theorem quarter_of_spec (block : Array Std.U8 64#usize) (number : Std.Usize) (inside : number.val < 4) :
    avx2_tweakable.quarter_of block number ⦃ quarter =>
      outputValues quarter = ((byteValues block.val).drop (16 * number.val)).take 16 ⦄ := by
  have length : (wholeChunks 16#usize (Array.to_slice block)).val.length = 4 := by
    rw [wholeChunks_length]; simp [Array.to_slice]
  have there := List.getElem?_eq_getElem (show number.val < (wholeChunks 16#usize (Array.to_slice block)).val.length by
    omega)
  have quarter_is := wholeChunks_get 16#usize (Array.to_slice block) number.val _ there
  unfold avx2_tweakable.quarter_of avx2_vectors.whole_chunks
  simp only [lift, bind_ok, as_chunks_is 16#usize _ (by simp), uncurry_apply_pair, slice_read _ number _ there,
    WP.spec_ok]
  rw [outputValues, quarter_is, byteValues, List.map_take, List.map_drop]
  simp only [Array.to_slice, Slice.from_val, byteValues]
  rfl

theorem quarters_of_blocks_spec (blocks : Array (Array Std.U8 64#usize) 8#usize) (number : Std.Usize)
    (inside : number.val < 4) :
    avx2_tweakable.quarters_of_blocks blocks number ⦃ quarters => ∀ (place : Nat) (block : Array Std.U8 64#usize),
      blocks.val[place]? = some block → ∃ quarter : Value, quarters.val[place]? = some quarter ∧
        outputValues quarter = ((byteValues block.val).drop (16 * number.val)).take 16 ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := eight_elements blocks
  unfold avx2_tweakable.quarters_of_blocks
  have read (place : Std.Usize) (value : Array Std.U8 64#usize)
      (there : [b0, b1, b2, b3, b4, b5, b6, b7][place.val]? = some value) :=
    read_place (length := 8#usize) [b0, b1, b2, b3, b4, b5, b6, b7] rfl place value there
  rw [read 0#usize b0 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b0 number inside); intro q0 q0_is
  rw [read 1#usize b1 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b1 number inside); intro q1 q1_is
  rw [read 2#usize b2 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b2 number inside); intro q2 q2_is
  rw [read 3#usize b3 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b3 number inside); intro q3 q3_is
  rw [read 4#usize b4 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b4 number inside); intro q4 q4_is
  rw [read 5#usize b5 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b5 number inside); intro q5 q5_is
  rw [read 6#usize b6 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b6 number inside); intro q6 q6_is
  rw [read 7#usize b7 rfl, bind_ok]; apply WP.spec_bind (quarter_of_spec b7 number inside); intro q7 q7_is
  rw [WP.spec_ok]
  intro place block there
  rw [Array.make_val] at there ⊢
  rcases place with _ | _ | _ | _ | _ | _ | _ | _ | place <;> simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at there ⊢
  all_goals subst there
  · exact ⟨q0, rfl, q0_is⟩
  · exact ⟨q1, rfl, q1_is⟩
  · exact ⟨q2, rfl, q2_is⟩
  · exact ⟨q3, rfl, q3_is⟩
  · exact ⟨q4, rfl, q4_is⟩
  · exact ⟨q5, rfl, q5_is⟩
  · exact ⟨q6, rfl, q6_is⟩
  · exact ⟨q7, rfl, q7_is⟩

/-- A quarter of each of the eight blocks, in four registers. -/
theorem loaded_quarter (blocks : Array (Array Std.U8 64#usize) 8#usize) (number : Std.Usize) (inside : number.val < 4)
    {answer : Type} {rest : Array Avx2.Register 4#usize → Result answer} {post : answer → Prop}
    (next : ∀ registers : Array Avx2.Register 4#usize, (∀ (place : Nat) (block : Array Std.U8 64#usize), place < 8 →
      blocks.val[place]? = some block →
      valueAt registers place = ((byteValues block.val).drop (16 * number.val)).take 16) → rest registers ⦃ post ⦄) :
    (do
      let quarters ← avx2_tweakable.quarters_of_blocks blocks number
      let registers ← avx2_vectors.load_values quarters
      rest registers) ⦃ post ⦄ := by
  apply WP.spec_bind (quarters_of_blocks_spec blocks number inside); intro quarters quarters_are
  apply WP.spec_bind (load_values_spec quarters); intro registers registers_are
  refine next registers fun place block small there => ?_
  obtain ⟨quarter, quarter_there, quarter_is⟩ := quarters_are place block there
  rw [registers_are place small quarter quarter_there, quarter_is]

/-- A part of an array of registers is written again. -/
theorem part_written {total part : Std.Usize} (words : Array Avx2.Register total) (source : Array Avx2.Register part)
    (start stop : Std.Usize) (part_is : stop.val = start.val + part.val) (inside : stop.val ≤ total.val) :
    ∃ lent give_back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice core.core_arch.x86.__m256i)) words { start := start, «end» := stop }
        = ok (lent, give_back) ∧
      core.slice.Slice.copy_from_slice core.core_arch.x86.__m256i.Insts.CoreMarkerCopy lent (Array.to_slice source)
        = ok (Array.to_slice source) ∧
      (give_back (Array.to_slice source)).val = words.val.take start.val ++ source.val ++ words.val.drop stop.val := by
  have words_length : words.val.length = total.val := by simp
  have source_length : source.val.length = part.val := by simp
  have bounds : start ≤ stop ∧ stop.val ≤ (Array.to_slice words).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index_mut, bounds, and_self,
    ite_true, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [core.slice.Slice.copy_from_slice]
    apply ite_eq_left
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val, List.slice, List.length_take,
      List.length_drop]
    omega
  · rw [Array.from_slice_val]
    · have all : min source.val.length (words.val.length - start.val) = source.val.length := by omega
      have after : start.val + source.val.length = stop.val := by omega
      simp only [Slice.from_val, Array.to_slice, List.setSlice!, all, List.take_length, after]
    · simp [Array.to_slice]

/-- The same for the first registers. -/
theorem first_part_written {total part : Std.Usize} (words : Array Avx2.Register total)
    (source : Array Avx2.Register part)
    (inside : part.val ≤ total.val) :
    ∃ lent give_back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice core.core_arch.x86.__m256i)) words { «end» := part }
        = ok (lent, give_back) ∧
      core.slice.Slice.copy_from_slice core.core_arch.x86.__m256i.Insts.CoreMarkerCopy lent (Array.to_slice source)
        = ok (Array.to_slice source) ∧
      (give_back (Array.to_slice source)).val = source.val ++ words.val.drop part.val := by
  have words_length : words.val.length = total.val := by simp
  have source_length : source.val.length = part.val := by simp
  have bounds : part.val ≤ (Array.to_slice words).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, bounds,
    ite_true, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [core.slice.Slice.copy_from_slice]
    apply ite_eq_left
    apply UScalar.eq_of_val_eq
    simp
    omega
  · rw [Array.from_slice_val]
    · simp [Array.to_slice, List.setSlice!, source_length, show min part.val total.val = part.val by omega]
    · simp [Array.to_slice]

/-- The same for the last registers. -/
theorem last_part_written {total part : Std.Usize} (words : Array Avx2.Register total)
    (source : Array Avx2.Register part)
    (start : Std.Usize) (part_is : total.val = start.val + part.val) :
    ∃ lent give_back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice core.core_arch.x86.__m256i)) words { start := start }
        = ok (lent, give_back) ∧
      core.slice.Slice.copy_from_slice core.core_arch.x86.__m256i.Insts.CoreMarkerCopy lent (Array.to_slice source)
        = ok (Array.to_slice source) ∧
      (give_back (Array.to_slice source)).val = words.val.take start.val ++ source.val := by
  have words_length : words.val.length = total.val := by simp
  have source_length : source.val.length = part.val := by simp
  have bounds : start.val ≤ (Array.to_slice words).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, bounds,
    ite_true, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [core.slice.Slice.copy_from_slice]
    apply ite_eq_left
    apply UScalar.eq_of_val_eq
    simp
    omega
  · rw [Array.from_slice_val]
    · have all : min source.val.length (words.val.length - start.val) = source.val.length := by omega
      have none_after : words.val.drop (start.val + source.val.length) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [Slice.from_val, Array.to_slice, List.setSlice!, all, List.take_length, none_after, List.append_nil]
    · simp [Array.to_slice]

theorem four_quarters (bytes : List Nat) (length : bytes.length = 64) :
    (bytes.drop (16 * 0)).take 16 ++ (bytes.drop (16 * 1)).take 16 ++ (bytes.drop (16 * 2)).take 16
      ++ (bytes.drop (16 * 3)).take 16 = bytes := by
  rw [List.take_of_length_le (l := bytes.drop (16 * 3)) (by rw [List.length_drop]; omega)]
  apply List.ext_getElem?
  intro place
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop, List.getElem?_take,
    List.getElem?_drop, length]
  split_ifs <;> (congr 1; omega)

theorem words_of_blocks_spec (blocks : Array (Array Std.U8 64#usize) 8#usize) :
    avx2_tweakable.words_of_blocks blocks ⦃ words => ∀ (place : Nat) (block : Array Std.U8 64#usize), place < 8 →
      blocks.val[place]? = some block → wordsAt words.val place = blockWords (byteValues block.val) ⦄ := by
  have per_value : avx2_vectors.WORDS_PER_VALUE = 4#usize := by simp only [global_simps]
  have times (many : Std.Usize) (total : Std.Usize) (small : many.val * 4 = total.val) :
      many * 4#usize = ok total := by
    obtain ⟨product, product_is, value⟩ := value_of_spec (Usize.mul_spec (x := many) (y := 4#usize) (by
      have : (4#usize).val = 4 := rfl
      rw [this, small]; scalar_tac))
    rw [product_is, UScalar.eq_of_val_eq (value.trans small)]
  unfold avx2_tweakable.words_of_blocks
  refine loaded_quarter blocks 0#usize (by decide) fun first first_is => ?_
  refine loaded_quarter blocks 1#usize (by decide) fun second second_is => ?_
  refine loaded_quarter blocks 2#usize (by decide) fun third third_is => ?_
  refine loaded_quarter blocks 3#usize (by decide) fun fourth fourth_is => ?_
  have read (place : Std.Usize) (value : Array Avx2.Register 4#usize)
      (there : [first, second, third, fourth][place.val]? = some value) :=
    read_place (length := 4#usize) [first, second, third, fourth] rfl place value there
  rw [read 0#usize first rfl, bind_ok, read 1#usize second rfl, bind_ok, read 2#usize third rfl, bind_ok,
    read 3#usize fourth rfl, bind_ok]
  apply WP.spec_bind zero_each; intro empty _
  simp only [per_value, lift, bind_ok, times 2#usize 8#usize rfl, times 3#usize 12#usize rfl]
  obtain ⟨lent, give_back, lent_is, copied_is, words1⟩ := first_part_written (Array.repeat 16#usize empty) first (by
    decide)
  simp only [lent_is, copied_is, bind_ok, uncurry_apply_pair]
  generalize give_back (Array.to_slice first) = written1 at words1 ⊢
  obtain ⟨lent, give_back, lent_is, copied_is, words2⟩ := part_written written1 second 4#usize 8#usize rfl (by decide)
  simp only [lent_is, copied_is, bind_ok, uncurry_apply_pair]
  generalize give_back (Array.to_slice second) = written2 at words2 ⊢
  obtain ⟨lent, give_back, lent_is, copied_is, words3⟩ := part_written written2 third 8#usize 12#usize rfl (by decide)
  simp only [lent_is, copied_is, bind_ok, uncurry_apply_pair]
  generalize give_back (Array.to_slice third) = written3 at words3 ⊢
  obtain ⟨lent, give_back, lent_is, copied_is, words4⟩ := last_part_written written3 fourth 12#usize rfl
  simp only [lent_is, copied_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
  generalize give_back (Array.to_slice fourth) = written4 at words4 ⊢
  have four (registers : Array Avx2.Register 4#usize) : registers.val.length = 4 := by simp
  have all : written4.val = first.val ++ second.val ++ third.val ++ fourth.val := by
    rw [words4, words3, words2, words1]
    obtain ⟨a0, a1, a2, a3, rfl⟩ := four_elements first
    obtain ⟨b0, b1, b2, b3, rfl⟩ := four_elements second
    obtain ⟨c0, c1, c2, c3, rfl⟩ := four_elements third
    simp
  intro place block small there
  rw [← words_of_wordBytes (wordsAt written4.val place) (by simp [wordsAt])]
  congr 1
  have parts : wordBytes (wordsAt written4.val place)
      = valueAt first place ++ valueAt second place ++ valueAt third place ++ valueAt fourth place := by
    simp only [all, wordsAt, valueAt, List.map_append, wordBytes_append]
  rw [parts, first_is place block small there, second_is place block small there, third_is place block small there,
    fourth_is place block small there]
  exact four_quarters _ (by rw [byteValues_length]; simp)

/-! ## Blocks eight by eight -/

theorem eight_places_spec (first count : Std.Usize) (some_left : first.val < count.val)
    (room : first.val + 8 ≤ Usize.max) :
    avx2_tweakable.eight_places first count ⦃ places => ∀ place, place < 8 →
      (places.val[place]?).map (fun number : Std.Usize => number.val) = some (min (first.val + place) (count.val - 1)) ⦄
        := by
  obtain ⟨last, last_is, last_value⟩ := value_of_spec (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
  have last_value : last.val = count.val - 1 := by
    have one : (1#usize).val = 1 := rfl
    omega
  have next (more : Std.Usize) (few : more.val ≤ 7) : ∃ sum : Std.Usize,
    first + more = ok sum ∧ sum.val = first.val + more.val :=
    value_of_spec (Usize.add_spec (x := first) (y := more) (by scalar_tac))
  obtain ⟨n1, n1_is, v1⟩ := next 1#usize (by decide)
  obtain ⟨n2, n2_is, v2⟩ := next 2#usize (by decide)
  obtain ⟨n3, n3_is, v3⟩ := next 3#usize (by decide)
  obtain ⟨n4, n4_is, v4⟩ := next 4#usize (by decide)
  obtain ⟨n5, n5_is, v5⟩ := next 5#usize (by decide)
  obtain ⟨n6, n6_is, v6⟩ := next 6#usize (by decide)
  obtain ⟨n7, n7_is, v7⟩ := next 7#usize (by decide)
  have at_most (number : Std.Usize) : (core.cmp.impls.OrdUsize.min number last).val = min number.val (count.val - 1) :=
    by
    rw [← last_value]; simp
  unfold avx2_tweakable.eight_places
  simp only [last_is, n1_is, n2_is, n3_is, n4_is, n5_is, n6_is, n7_is, bind_ok, lift, WP.spec_ok]
  intro place inside
  rw [Array.make_val]
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3 ∨ place = 4 ∨ place = 5 ∨ place = 6 ∨ place = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, at_most, v1, v2, v3, v4, v5, v6, v7]
      <;> rfl

/-- The words of the blocks from `first` on; past the last block, the last one again. -/
theorem words_of_group_spec (blocks : Slice (Array Std.U8 64#usize)) (first : Std.Usize)
    (some_left : first.val < blocks.length)
    (room : first.val + 8 ≤ Usize.max) :
    avx2_tweakable.words_of_group blocks first ⦃ words => ∀ (place : Nat) (block : Array Std.U8 64#usize), place < 8 →
      blocks.val[first.val + place]? = some block → wordsAt words.val place = blockWords (byteValues block.val) ⦄ := by
  have length : blocks.val.length = blocks.length := rfl
  unfold avx2_tweakable.words_of_group
  apply WP.spec_bind (eight_places_spec first (Slice.len blocks) (by rw [Slice.len_val]; exact some_left) room)
  intro places places_are
  rw [Slice.len_val] at places_are
  have read (number : Std.Usize) (inside : number.val < 8) : ∃ place block, Array.index_usize places number = ok place ∧
      Slice.index_usize blocks place = ok block ∧ blocks.val[min (first.val + number.val) (blocks.length - 1)]?
        = some block := by
    obtain ⟨place, there, place_is⟩ := Option.map_eq_some_iff.mp (places_are number.val inside)
    have in_blocks : min (first.val + number.val) (blocks.length - 1) < blocks.val.length := by omega
    refine ⟨place, _, array_read places number place there, ?_, List.getElem?_eq_getElem in_blocks⟩
    exact slice_read blocks place _ (by rw [place_is]; exact List.getElem?_eq_getElem in_blocks)
  obtain ⟨p0, b0, p0_is, b0_is, t0⟩ := read 0#usize (by decide)
  obtain ⟨p1, b1, p1_is, b1_is, t1⟩ := read 1#usize (by decide)
  obtain ⟨p2, b2, p2_is, b2_is, t2⟩ := read 2#usize (by decide)
  obtain ⟨p3, b3, p3_is, b3_is, t3⟩ := read 3#usize (by decide)
  obtain ⟨p4, b4, p4_is, b4_is, t4⟩ := read 4#usize (by decide)
  obtain ⟨p5, b5, p5_is, b5_is, t5⟩ := read 5#usize (by decide)
  obtain ⟨p6, b6, p6_is, b6_is, t6⟩ := read 6#usize (by decide)
  obtain ⟨p7, b7, p7_is, b7_is, t7⟩ := read 7#usize (by decide)
  simp only [p0_is, b0_is, p1_is, b1_is, p2_is, b2_is, p3_is, b3_is, p4_is, b4_is, p5_is, b5_is, p6_is, b6_is, p7_is,
    b7_is, bind_ok]
  apply WP.spec_mono (words_of_blocks_spec _)
  intro words words_are place block small there
  have inside : first.val + place < blocks.val.length := (List.getElem?_eq_some_iff.mp there).1
  apply words_are place block small
  rw [Array.make_val, ← there]
  have same : min (first.val + place) (blocks.length - 1) = first.val + place := by omega
  rw [← same]
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3 ∨ place = 4 ∨ place = 5 ∨ place = 6 ∨ place = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact t0.symm
  · exact t1.symm
  · exact t2.symm
  · exact t3.symm
  · exact t4.symm
  · exact t5.symm
  · exact t6.symm
  · exact t7.symm

/-- The outputs of a group go to the places from `first` on, as many as there are; the others stay. -/
theorem write_hashes_spec (outputs : Slice Value) (first : Std.Usize) (hashes : Array Value 8#usize)
    (some_left : first.val < outputs.length) (room : first.val + 8 ≤ Usize.max) :
    avx2_tweakable.write_hashes outputs first hashes ⦃ written => written.length = outputs.length ∧
      ∀ place, place < outputs.length → written.val[place]? =
        if first.val ≤ place ∧ place < first.val + 8 then hashes.val[place - first.val]? else outputs.val[place]? ⦄ :=
          by
  have length_is : (Slice.len outputs).val = outputs.length := Slice.len_val outputs
  have eight : avx2_vectors.LANES = 8#usize := by simp only [global_simps]
  obtain ⟨left, left_is, left_value⟩ := value_of_spec
    (Usize.sub_spec (x := Slice.len outputs) (y := first) (by scalar_tac))
  have left_value : left.val = outputs.length - first.val := by omega
  have count_is : (core.cmp.impls.OrdUsize.min 8#usize left).val = min 8 (outputs.length - first.val) := by
    rw [← left_value]; simp
  unfold avx2_tweakable.write_hashes
  simp only [left_is, eight, bind_ok, lift]
  generalize core.cmp.impls.OrdUsize.min 8#usize left = count at count_is ⊢
  unfold avx2_tweakable.write_hashes_loop
  apply loop.spec_decr_nat (fun current => count.val - current.2.val)
    (fun current => current.2.val ≤ count.val ∧ current.1.length = outputs.length ∧
      ∀ place, place < outputs.length → current.1.val[place]? =
        if first.val ≤ place ∧ place < first.val + current.2.val then hashes.val[place - first.val]? else
          outputs.val[place]?)
  · rintro ⟨written, lane⟩ ⟨small, same_length, written_are⟩
    dsimp only at small same_length written_are ⊢
    unfold avx2_tweakable.write_hashes_loop.body
    by_cases more : lane.val < count.val
    · have below : lane < count := more
      have lane_inside : lane.val < hashes.val.length := by
        have : hashes.val.length = 8 := by simp
        omega
      have hash_there := List.getElem?_eq_getElem lane_inside
      obtain ⟨place, place_is, place_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := lane) (by scalar_tac))
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = lane.val + 1 := next_value
      have place_inside : place.val < written.val.length := by
        have : written.val.length = written.length := rfl
        omega
      simp only [below, ite_true, array_read hashes lane _ hash_there, place_is, next_is, bind_ok,
        slice_write written place _ hashes.val[lane.val] (List.getElem?_eq_getElem place_inside), WP.spec_ok]
      refine ⟨⟨by omega, by simpa using same_length, fun other inside => ?_⟩, by omega⟩
      rw [Slice.set_val_eq, List.getElem?_set]
      by_cases same : place.val = other
      · rw [ite_eq_left same, ite_eq_left (by omega), ite_eq_left (by omega), show other - first.val = lane.val by
          omega, hash_there]
      · rw [ite_eq_right same, written_are other inside]
        by_cases earlier : first.val ≤ other ∧ other < first.val + lane.val
        · rw [ite_eq_left earlier, ite_eq_left (by omega)]
        · rw [ite_eq_right earlier, ite_eq_right (by omega)]
    · have past : ¬ lane < count := more
      simp only [past, ite_false, WP.spec_ok]
      refine ⟨same_length, fun place inside => ?_⟩
      rw [written_are place inside]
      have all : lane.val = min 8 (outputs.length - first.val) := by omega
      by_cases here : first.val ≤ place ∧ place < first.val + lane.val
      · rw [ite_eq_left here, ite_eq_left (by omega)]
      · rw [ite_eq_right here, ite_eq_right (by omega)]
  · refine ⟨Nat.zero_le _, rfl, fun place _ => ?_⟩
    rw [ite_eq_right (by have : (0#usize).val = 0 := rfl; dsimp only; omega)]

/-- **Many blocks from one state, eight at once**: the output of each block goes to its place. -/
theorem hash_all_blocks_spec (from_ : avx2_hashes.Start) (start : HashWords)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice Value) (same_length : outputs.length = blocks.length) (few : blocks.length + 8 ≤ Usize.max) :
    avx2_tweakable.hash_all_blocks from_ blocks outputs ⦃ hashed => FirstHashed start blocks hashed blocks.length ⦄ :=
      by
  have eight : avx2_vectors.LANES = 8#usize := by simp only [global_simps]
  have count_is : (core.cmp.impls.OrdUsize.min (Slice.len blocks) (Slice.len outputs)).val = blocks.length := by
    rw [core.cmp.impls.OrdUsize.min_val, Slice.len_val, Slice.len_val, same_length, Nat.min_self]
  unfold avx2_tweakable.hash_all_blocks
  simp only [bind_ok, lift]
  generalize core.cmp.impls.OrdUsize.min (Slice.len blocks) (Slice.len outputs) = count at count_is ⊢
  unfold avx2_tweakable.hash_all_blocks_loop
  apply loop.spec_decr_nat (fun current => blocks.length + 8 - current.2.val)
    (fun current => current.2.val ≤ blocks.length + 7 ∧ FirstHashed start blocks current.1
      (min current.2.val blocks.length))
  · rintro ⟨written, first⟩ ⟨small, done⟩
    dsimp only at small done ⊢
    unfold avx2_tweakable.hash_all_blocks_loop.body
    by_cases more : first.val < count.val
    · have below : first < count := more
      have room : first.val + 8 ≤ Usize.max := by omega
      simp only [below, ite_true]
      apply WP.spec_bind (words_of_group_spec blocks first (by omega) room); intro words words_are
      apply WP.spec_bind (after_blocks_spec from_ words); intro after after_is
      apply WP.spec_bind (hashes_spec after); intro registers registers_are
      apply WP.spec_bind (store_values_spec registers); intro hashes hashes_are
      obtain ⟨written_length, _, earlier⟩ := done
      apply WP.spec_bind (write_hashes_spec written first hashes (by omega) room); intro next ⟨next_length, next_is⟩
      obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := 8#usize) (by
        have : (8#usize).val = 8 := rfl
        omega))
      have sum_value : sum.val = first.val + 8 := sum_value
      simp only [eight, sum_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, by omega, by omega, fun index before => ?_⟩, by omega⟩
      have inside : index < blocks.val.length := by
        have : blocks.val.length = blocks.length := rfl
        omega
      rw [next_is index (by omega)]
      by_cases here : first.val ≤ index ∧ index < first.val + 8
      · obtain ⟨place, rfl⟩ := Nat.exists_eq_add_of_le here.1
        have place_small : place < 8 := by omega
        have block_there := List.getElem?_eq_getElem inside
        rw [ite_eq_left here, Nat.add_sub_cancel_left, hashes_are place place_small, registers_are place,
          after_is place place_small, start_is place place_small, words_are place _ place_small block_there,
            block_there]
        rfl
      · rw [ite_eq_right here]
        exact earlier index (by omega)
    · have past : ¬ first < count := more
      simp only [past, ite_false, WP.spec_ok]
      rwa [show min first.val blocks.length = blocks.length by omega] at done
  · refine ⟨Nat.zero_le _, same_length, by omega, fun index before => ?_⟩
    have zero : (0#usize).val = 0 := rfl
    dsimp only at before
    omega

/-! ## One message, whose blocks follow each other -/

/-- The bytes of the blocks of one lane, one after the other. -/
def laneBytes (groups : List (Array (Array Std.U8 64#usize) 1#usize)) : List Nat :=
  groups.flatMap fun group => group.val.flatMap fun block => byteValues block.val

theorem one_block_group_spec (state : Array Std.U32 8#usize) (group : Array (Array Std.U8 64#usize) 1#usize) :
    sha256_portable_lanes.compress_one_block_group (Array.make 1#usize [state]) group ⦃ after =>
      ∃ next, after = Array.make 1#usize [next] ∧
        Sha256.hashWordsOf next = hashBlocks (Sha256.hashWordsOf state)
          (group.val.flatMap fun block => byteValues block.val) ⦄ := by
  obtain ⟨block, group_is⟩ := List.length_eq_one_iff.mp (by simp : group.val.length = 1)
  have two : (2#usize).val = 2 := rfl
  have states_are : (Array.to_slice (Array.make 1#usize [state])).val = [state] := by simp [Array.to_slice]
  have blocks_are : (Array.to_slice group).val = [block] := by simp [Array.to_slice, group_is]
  obtain ⟨giveBack, chunks_are, given⟩ := as_chunks_mut_gives 2#usize (Array.to_slice (Array.make 1#usize [state])) (by
    decide)
  have no_pair : (wholeChunks 2#usize (Array.to_slice (Array.make 1#usize [state]))).val = [] :=
    List.eq_nil_of_length_eq_zero (by rw [wholeChunks_length, states_are, two, List.length_singleton])
  have state_left : (afterChunks 2#usize (Array.to_slice (Array.make 1#usize [state]))).val = [state] := by
    simp [afterChunks, Array.to_slice]
  have block_left : (afterChunks 2#usize (Array.to_slice group)).val = [block] := by
    simp [afterChunks, Array.to_slice, group_is]
  have none_turns : ¬ 0#usize < Slice.len (wholeChunks 2#usize (Array.to_slice (Array.make 1#usize [state]))) := by
    have : (Slice.len (wholeChunks 2#usize (Array.to_slice (Array.make 1#usize [state])))).val = 0 := by
      rw [Slice.len_val, Slice.length, no_pair]; rfl
    scalar_tac
  have some_left : core.slice.Slice.is_empty (afterChunks 2#usize (Array.to_slice (Array.make 1#usize [state])))
    = ok false := by
    simp [core.slice.Slice.is_empty, state_left]
  unfold sha256_portable_lanes.compress_one_block_group
  simp only [Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair, chunks_are,
    as_chunks_is 2#usize _ (by decide : (2#usize).val ≠ 0)]
  unfold sha256_portable_lanes.compress_one_block_group_loop
  rw [loop]
  simp only [sha256_portable_lanes.compress_one_block_group_loop.body, none_turns, ite_false, bind_ok, some_left,
    Bool.false_eq_true, slice_read_mut _ 0#usize state (by rw [state_left]; rfl),
      slice_read _ 0#usize block (by rw [block_left]; rfl),
    uncurry_apply_pair]
  apply WP.spec_bind (Sha256.compress_block_spec state block)
  intro next next_is
  rw [WP.spec_ok]
  have back := given (wholeChunks 2#usize (Array.to_slice (Array.make 1#usize [state])))
    ((afterChunks 2#usize (Array.to_slice (Array.make 1#usize [state]))).set 0#usize next) (by
      rw [no_pair, Slice.set_val_eq, state_left, states_are]; rfl)
  rw [no_pair, Slice.set_val_eq, state_left] at back
  refine ⟨next, ?_, ?_⟩
  · apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ (by rw [back]; rfl), back]
    rfl
  · rw [next_is, group_is, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hashBlocks_block _ _ (by rw [byteValues_length]; simp)]
    rfl

/-- **A message cut into blocks, on the portable lanes**: the hash of these blocks. -/
theorem one_lane_portable_spec (lanes : avx2_lanes.Avx2Lanes) (state : Array Std.U32 8#usize)
    (groups : Slice (Array (Array Std.U8 64#usize) 1#usize)) :
    avx2_lanes.Avx2Lanes.compress_lanes lanes (Array.make 1#usize [state]) groups ⦃ after =>
      Sha256.hashWordsOf (after.val[0]'(by simp)) = hashBlocks (Sha256.hashWordsOf state) (laneBytes groups.val) ⦄ := by
  unfold avx2_lanes.Avx2Lanes.compress_lanes sha256_portable_lanes.compress_lanes
    sha256_portable_lanes.compress_lanes_loop
  have whole_blocks (some_groups : List (Array (Array Std.U8 64#usize) 1#usize)) : (laneBytes some_groups).length % 64
    = 0 := by
    induction some_groups with
    | nil => rfl
    | cons group more known =>
      obtain ⟨block, group_is⟩ := List.length_eq_one_iff.mp (by simp : group.val.length = 1)
      have length : (byteValues block.val).length = 64 := by rw [byteValues_length]; simp
      simp only [laneBytes, List.flatMap_cons, List.length_append] at known ⊢
      rw [group_is, List.flatMap_cons, List.flatMap_nil, List.append_nil, length]
      omega
  have all : groups.val.length = groups.length := rfl
  apply loop.spec_decr_nat (fun current => groups.length - current.2.val)
    (fun current => current.2.val ≤ groups.length ∧ ∃ now, current.1 = Array.make 1#usize [now] ∧
      Sha256.hashWordsOf now = hashBlocks (Sha256.hashWordsOf state) (laneBytes (groups.val.take current.2.val)))
  · rintro ⟨states, group⟩ ⟨small, now, now_is, now_hash⟩
    dsimp only at small now_is now_hash ⊢
    subst now_is
    unfold sha256_portable_lanes.compress_lanes_loop.body
    by_cases more : group.val < groups.length
    · have below : group < Slice.len groups := by scalar_tac
      have there := List.getElem?_eq_getElem (show group.val < groups.val.length from more)
      obtain ⟨next, next_is, next_value⟩ := next_index group (Slice.len groups) (by rw [Slice.len_val]; exact more)
      simp only [below, ite_true, slice_read groups group _ there, bind_ok]
      apply WP.spec_bind (one_block_group_spec now _)
      rintro _ ⟨after, rfl, after_hash⟩
      simp only [next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, after, rfl, ?_⟩, by omega⟩
      rw [after_hash, now_hash, ← hashBlocks_append _ _ _ (whole_blocks _), next_value, List.take_add_one, there,
        laneBytes, laneBytes,
        List.flatMap_append]
      simp
    · have past : ¬ group < Slice.len groups := by scalar_tac
      simp only [past, ite_false, WP.spec_ok]
      rw [show group.val = groups.val.length by omega, List.take_length] at now_hash
      simpa using now_hash
  · exact ⟨Nat.zero_le _, state, rfl, by rw [show (0#usize).val = 0 from rfl, List.take_zero]; rfl⟩

end ShrincsProofs.Rust.Avx2Blocks
