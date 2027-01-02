/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Small arrays, and a slice cut into chunks (`as_chunks` and `as_chunks_mut` of the standard library).
-/
import ShrincsProofs.Rust.StandardLibrary
import ShrincsProofs.Rust.Loops

open Aeneas Aeneas.Std Result
open ShrincsProofs.Rust.Loops

namespace ShrincsProofs.Rust.Chunks

/-! ## Small arrays -/

/-- Reading a known array at a known place. -/
theorem read_place {item : Type} {length : Std.Usize} (values : List item) (right_length : values.length = length.val)
    (index : Std.Usize) (value : item) (there : values[index.val]? = some value) :
    Array.index_usize (Array.make length values right_length) index = ok value := by
  simp [Array.index_usize, Array.make, there]

/-- Any array of four is made of its four elements. -/
theorem four_elements {item : Type} (values : Array item 4#usize) :
    ∃ first second third fourth, values = Array.make 4#usize [first, second, third, fourth] := by
  have length : values.val.length = 4 := by simp
  match list : values.val, length with
  | [first, second, third, fourth], _ =>
    refine ⟨first, second, third, fourth, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- The same as `every_place_of_array`, for a loop that gives something more than the array at its end. -/
theorem every_place_giving {length : Std.Usize} {item answer : Type} (good : Nat → item → item → Prop)
    (body : Array item length × Std.Usize → Result (ControlFlow (Array item length × Std.Usize) answer))
    (give : Array item length → answer) (start : Array item length)
    (turn : ∀ (current : Array item length) (index : Std.Usize) (before : item), index.val < length.val →
      current.val[index.val]? = some before → start.val[index.val]? = some before →
      body (current, index) ⦃ result => ∃ after next, result = ControlFlow.cont (current.set index after, next) ∧
        next.val = index.val + 1 ∧ good index.val before after ⦄)
    (stop : ∀ (current : Array item length) (index : Std.Usize), length.val ≤ index.val →
      body (current, index) ⦃ result => result = ControlFlow.done (give current) ⦄) :
    loop body (start, 0#usize) ⦃ result => ∃ last : Array item length, result = give last ∧
      ∀ (place : Nat) (before : item), start.val[place]? = some before →
        ∃ after, last.val[place]? = some after ∧ good place before after ⦄ := by
  have start_length : start.val.length = length.val := by simp
  apply loop.spec_decr_nat (fun current => length.val - current.2.val)
    (fun current => DoneBefore good start.val current.1.val current.2.val)
  · rintro ⟨current, index⟩ done
    dsimp only at done ⊢
    by_cases inside : index.val < length.val
    · have start_is : start.val[index.val]? = some (start.val[index.val]'(by omega)) := List.getElem?_eq_getElem _
      have current_is := done.2 _ _ start_is
      rw [ite_eq_right (by omega)] at current_is
      apply WP.spec_mono (turn current index _ inside current_is start_is)
      rintro _ ⟨after, next, rfl, next_is, is_good⟩
      dsimp only
      rw [Array.set_val_eq, next_is]
      exact ⟨doneBefore_next good _ _ _ _ _ done current_is is_good, by omega⟩
    · apply WP.spec_mono (stop current index (by omega))
      rintro _ rfl
      refine ⟨current, rfl, fun place before before_is => ?_⟩
      have place_inside := (List.getElem?_eq_some_iff.mp before_is).1
      have here := done.2 place before before_is
      rw [ite_eq_left (by omega)] at here
      exact here
  · refine ⟨rfl, fun place before before_is => ?_⟩
    rw [ite_eq_right (by simp)]
    exact before_is

theorem slice_write {item : Type} (values : Slice item) (index : Std.Usize) (old new : item)
    (there : values.val[index.val]? = some old) : Slice.update values index new = ok (values.set index new) := by
  simp only [Slice.update, there]
  rfl

/-! ## Chunks -/

theorem wholeChunks_length {item : Type} (N : Std.Usize) (items : Slice item) :
    (wholeChunks N items).val.length = items.val.length / N.val := by simp [wholeChunks]

theorem wholeChunks_get {item : Type} (N : Std.Usize) (items : Slice item) (place : Nat) (chunk : Array item N)
    (there : (wholeChunks N items).val[place]? = some chunk) :
    chunk.val = (items.val.drop (N.val * place)).take N.val := by
  have inside : place < items.val.length / N.val := by
    rw [← wholeChunks_length]; exact (List.getElem?_eq_some_iff.mp there).1
  simp only [wholeChunks, Slice.from_val, List.getElem?_ofFn, inside, ↓reduceDIte, Option.some.injEq] at there
  rw [← there, chunkAt, Array.from_val]

/-- The chunks one after the other, then what is left over, are the items. -/
theorem chunks_join {item : Type} (N : Std.Usize) (items : Slice item) :
    (wholeChunks N items).val.flatMap (fun chunk => chunk.val) ++ (afterChunks N items).val = items.val := by
  have up_to (count : Nat) (inside : count ≤ items.val.length / N.val) :
      ((wholeChunks N items).val.take count).flatMap (fun chunk => chunk.val) = items.val.take (N.val * count) := by
    induction count with
    | zero => simp
    | succ count induction_hypothesis =>
      have there : count < (wholeChunks N items).val.length := by rw [wholeChunks_length]; omega
      have chunk_is := wholeChunks_get N items count _ (List.getElem?_eq_getElem there)
      rw [List.take_add_one, List.getElem?_eq_getElem there, List.flatMap_append, induction_hypothesis (by omega)]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [chunk_is, Nat.mul_succ, List.take_add]
  have all := up_to _ (Nat.le_refl _)
  rw [List.take_of_length_le (by rw [wholeChunks_length])] at all
  rw [all, afterChunks, Slice.from_val, List.take_append_drop]

/-- Chunks related one by one, and what is left over, make related lists. -/
theorem joined_related {item other : Type} {N : Std.Usize} (good : item → other → Prop) (first : List (Array item N))
    (second : List (Array other N)) (first_after : List item) (second_after : List other)
    (chunks_good : List.Forall₂ (fun one two => List.Forall₂ good one.val two.val) first second)
    (after_good : List.Forall₂ good first_after second_after) :
    List.Forall₂ good (first.flatMap (fun chunk => chunk.val) ++ first_after)
      (second.flatMap (fun chunk => chunk.val) ++ second_after) :=
  List.rel_append (List.rel_flatMap (P := good) chunks_good (fun _ _ related => related)) after_good

theorem as_chunks_is {item : Type} (N : Std.Usize) (items : Slice item) (some_items : N.val ≠ 0) :
    core.slice.Slice.as_chunks N items = ok (wholeChunks N items, afterChunks N items) := by
  rw [core.slice.Slice.as_chunks, ite_eq_right some_items]

/-- What is written in the chunks and after them is what the slice becomes. -/
theorem as_chunks_mut_gives {item : Type} (N : Std.Usize) (items : Slice item) (some_items : N.val ≠ 0) :
    ∃ giveBack, core.slice.Slice.as_chunks_mut N items = ok ((wholeChunks N items, afterChunks N items), giveBack) ∧
      ∀ (chunks : Slice (Array item N)) (after : Slice item),
        (chunks.val.flatMap (fun chunk => chunk.val) ++ after.val).length = items.val.length →
        (giveBack (chunks, after)).val = chunks.val.flatMap (fun chunk => chunk.val) ++ after.val := by
  unfold core.slice.Slice.as_chunks_mut
  rw [ite_eq_right some_items]
  refine ⟨_, rfl, fun chunks after same_length => ?_⟩
  simp only [dite_eq_left same_length, Slice.from_val]

/-- The same, when each item written is good for the one it replaces. -/
theorem as_chunks_mut_is {item : Type} (N : Std.Usize) (items : Slice item) (some_items : N.val ≠ 0)
    (good : item → item → Prop) :
    ∃ giveBack, core.slice.Slice.as_chunks_mut N items = ok ((wholeChunks N items, afterChunks N items), giveBack) ∧
      ∀ (chunks : Slice (Array item N)) (after : Slice item),
        List.Forall₂ (fun old new : Array item N => List.Forall₂ good old.val new.val) (wholeChunks N items).val chunks.val →
        List.Forall₂ good (afterChunks N items).val after.val →
        List.Forall₂ good items.val (giveBack (chunks, after)).val := by
  obtain ⟨giveBack, chunks_are, gives⟩ := as_chunks_mut_gives N items some_items
  refine ⟨giveBack, chunks_are, fun chunks after chunks_good after_good => ?_⟩
  have all_good := joined_related good (wholeChunks N items).val chunks.val _ _ chunks_good after_good
  rw [chunks_join] at all_good
  rw [gives chunks after all_good.length_eq.symm]
  exact all_good

end ShrincsProofs.Rust.Chunks
