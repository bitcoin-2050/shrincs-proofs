/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Loops of the translated Rust that go over an array or a slice by index, and change one place at each turn.
-/
import Aeneas

open Aeneas Aeneas.Std Result

namespace ShrincsProofs.Rust.Loops

/-! ## Reading and writing one place -/

theorem array_read {item : Type} {length : Std.Usize} (values : Array item length) (index : Std.Usize) (value : item)
    (there : values.val[index.val]? = some value) : Array.index_usize values index = ok value := by
  simp [Array.index_usize, there]

theorem array_read_mut {item : Type} {length : Std.Usize} (values : Array item length) (index : Std.Usize) (value : item)
    (there : values.val[index.val]? = some value) :
    Array.index_mut_usize values index = ok (value, Aeneas.Std.Array.set values index) := by
  simp [Array.index_mut_usize, array_read values index value there]

theorem array_write {item : Type} {length : Std.Usize} (values : Array item length) (index : Std.Usize)
    (old new : item) (there : values.val[index.val]? = some old) :
    Array.update values index new = ok (Aeneas.Std.Array.set values index new) := by
  simp [Array.update, Aeneas.Std.Array.set, there]

theorem slice_read {item : Type} (values : Slice item) (index : Std.Usize) (value : item)
    (there : values.val[index.val]? = some value) : Slice.index_usize values index = ok value := by
  simp [Slice.index_usize, there]

theorem slice_read_mut {item : Type} (values : Slice item) (index : Std.Usize) (value : item)
    (there : values.val[index.val]? = some value) :
    Slice.index_mut_usize values index = ok (value, Slice.set values index) := by
  simp [Slice.index_mut_usize, slice_read values index value there]

/-- The place after one that is below a length. -/
theorem next_index (index length : Std.Usize) (below : index.val < length.val) :
    ∃ next : Std.Usize, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  have small : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, next_is, next_value⟩ : ∃ next : Std.Usize, index + 1#usize = ok next ∧
      next.val = index.val + (1#usize).val := by
    have kept := Usize.add_spec (x := index) (y := 1#usize) small
    cases sum : index + 1#usize using Result.cases with
    | ret value => exact ⟨value, rfl, by rw [sum] at kept; simpa using kept⟩
    | vis effect continuation => rw [sum] at kept; exact absurd kept (by simp)
    | div => rw [sum] at kept; exact absurd kept (by simp)
  exact ⟨next, next_is, by simpa using next_value⟩

/-! ## Two lists, place by place -/

theorem related_of_places {item other : Type} (good : item → other → Prop) (first : List item) (second : List other)
    (same_length : second.length = first.length)
    (places : ∀ (place : Nat) (before : item), first[place]? = some before →
      ∃ after, second[place]? = some after ∧ good before after) :
    List.Forall₂ good first second := by
  induction first generalizing second with
  | nil => rw [List.length_eq_zero_iff.mp same_length]; exact List.Forall₂.nil
  | cons head tail induction_hypothesis =>
    cases second with
    | nil => simp at same_length
    | cons second_head second_tail =>
      obtain ⟨after, after_is, head_good⟩ := places 0 head rfl
      cases after_is
      exact List.Forall₂.cons head_good (induction_hypothesis second_tail (by simpa using same_length)
        (fun place before before_is => places (place + 1) before before_is))

theorem place_of_related {item other : Type} {good : item → other → Prop} {first : List item} {second : List other}
    (related : List.Forall₂ good first second) (place : Nat) (before : item) (there : first[place]? = some before) :
    ∃ after, second[place]? = some after ∧ good before after := by
  induction related generalizing place with
  | nil => simp at there
  | cons head_good _ induction_hypothesis =>
    cases place with
    | zero => cases there; exact ⟨_, rfl, head_good⟩
    | succ place => exact induction_hypothesis place there

/-! ## The loops -/

/-- What the loop keeps true: the places before `index` are done, the others wait, unchanged. -/
def DoneBefore {item : Type} (good : Nat → item → item → Prop) (start current : List item) (index : Nat) : Prop :=
  current.length = start.length ∧
  ∀ place before, start[place]? = some before →
    if place < index then ∃ after, current[place]? = some after ∧ good place before after
    else current[place]? = some before

theorem doneBefore_next {item : Type} (good : Nat → item → item → Prop) (start current : List item) (index : Nat)
    (before after : item) (done : DoneBefore good start current index) (there : current[index]? = some before)
    (is_good : good index before after) : DoneBefore good start (current.set index after) (index + 1) := by
  obtain ⟨same_length, places⟩ := done
  have inside : index < current.length := (List.getElem?_eq_some_iff.mp there).1
  refine ⟨by rw [List.length_set, same_length], fun place old old_is => ?_⟩
  have here := places place old old_is
  rw [List.getElem?_set]
  by_cases same : index = place
  · subst same
    rw [ite_eq_right (by omega)] at here
    rw [there] at here
    cases here
    rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left inside]
    exact ⟨after, rfl, is_good⟩
  · rw [ite_eq_right same]
    by_cases lower : place < index
    · rw [ite_eq_left lower] at here
      rw [ite_eq_left (by omega)]
      exact here
    · rw [ite_eq_right lower] at here
      rw [ite_eq_right (by omega)]
      exact here

/-- **A loop over every place**: when the body, at each place, writes there something good and goes to the next one,
then the loop ends, with something good at every place. -/
theorem every_place {container item : Type} (items : container → List item)
    (write : container → Std.Usize → item → container)
    (write_is : ∀ current index value, items (write current index value) = (items current).set index.val value)
    (good : Nat → item → item → Prop)
    (body : container × Std.Usize → Result (ControlFlow (container × Std.Usize) container)) (start : container)
    (turn : ∀ (current : container) (index : Std.Usize) (before : item), (items current).length = (items start).length →
      (items current)[index.val]? = some before → (items start)[index.val]? = some before →
      body (current, index) ⦃ result => ∃ after next, result = ControlFlow.cont (write current index after, next) ∧
        next.val = index.val + 1 ∧ good index.val before after ⦄)
    (stop : ∀ (current : container) (index : Std.Usize), (items current).length = (items start).length →
      (items start).length ≤ index.val → body (current, index) ⦃ result => result = ControlFlow.done current ⦄) :
    loop body (start, 0#usize) ⦃ result => (items result).length = (items start).length ∧
      ∀ place before, (items start)[place]? = some before →
        ∃ after, (items result)[place]? = some after ∧ good place before after ⦄ := by
  apply loop.spec_decr_nat (fun current => (items start).length - current.2.val)
    (fun current => DoneBefore good (items start) (items current.1) current.2.val)
  · rintro ⟨current, index⟩ done
    dsimp only at done ⊢
    by_cases inside : index.val < (items start).length
    · have start_is : (items start)[index.val]? = some (items start)[index.val] := List.getElem?_eq_getElem inside
      have current_is := done.2 _ _ start_is
      rw [ite_eq_right (by omega)] at current_is
      apply WP.spec_mono (turn current index _ done.1 current_is start_is)
      rintro _ ⟨after, next, rfl, next_is, is_good⟩
      dsimp only
      rw [write_is, next_is]
      exact ⟨doneBefore_next good _ _ _ _ _ done current_is is_good, by omega⟩
    · apply WP.spec_mono (stop current index done.1 (by omega))
      rintro _ rfl
      refine ⟨done.1, fun place before before_is => ?_⟩
      have place_inside := (List.getElem?_eq_some_iff.mp before_is).1
      have here := done.2 place before before_is
      rw [ite_eq_left (by omega)] at here
      exact here
  · refine ⟨rfl, fun place before before_is => ?_⟩
    rw [ite_eq_right (by simp)]
    exact before_is

/-- The same over an array. -/
theorem every_place_of_array {length : Std.Usize} {item : Type} (good : Nat → item → item → Prop)
    (body : Array item length × Std.Usize → Result (ControlFlow (Array item length × Std.Usize) (Array item length)))
    (start : Array item length)
    (turn : ∀ (current : Array item length) (index : Std.Usize) (before : item), index.val < length.val →
      current.val[index.val]? = some before → start.val[index.val]? = some before →
      body (current, index) ⦃ result => ∃ after next, result = ControlFlow.cont (current.set index after, next) ∧
        next.val = index.val + 1 ∧ good index.val before after ⦄)
    (stop : ∀ (current : Array item length) (index : Std.Usize), length.val ≤ index.val →
      body (current, index) ⦃ result => result = ControlFlow.done current ⦄) :
    loop body (start, 0#usize) ⦃ result => ∀ place before, start.val[place]? = some before →
      ∃ after, result.val[place]? = some after ∧ good place before after ⦄ := by
  have start_length : start.val.length = length.val := by simp
  have written (array : Array item length) (index : Std.Usize) (value : item) :
      (array.set index value).val = array.val.set index.val value := Array.set_val_eq array index value
  refine WP.spec_mono (every_place (container := Array item length) (fun array => array.val)
    (fun array index value => array.set index value) written good body start ?_ ?_) (fun result result_is => result_is.2)
  · intro current index before _ current_is start_is
    have inside := (List.getElem?_eq_some_iff.mp start_is).1
    exact turn current index before (by omega) current_is start_is
  · intro current index _ past
    exact stop current index (by omega)

/-- The same over a slice. -/
theorem every_place_of_slice {item : Type} (good : Nat → item → item → Prop)
    (body : Slice item × Std.Usize → Result (ControlFlow (Slice item × Std.Usize) (Slice item))) (start : Slice item)
    (turn : ∀ (current : Slice item) (index : Std.Usize) (before : item), current.length = start.length →
      current.val[index.val]? = some before → start.val[index.val]? = some before →
      body (current, index) ⦃ result => ∃ after next, result = ControlFlow.cont (current.set index after, next) ∧
        next.val = index.val + 1 ∧ good index.val before after ⦄)
    (stop : ∀ (current : Slice item) (index : Std.Usize), current.length = start.length → start.length ≤ index.val →
      body (current, index) ⦃ result => result = ControlFlow.done current ⦄) :
    loop body (start, 0#usize) ⦃ result => result.length = start.length ∧
      ∀ place before, start.val[place]? = some before →
        ∃ after, result.val[place]? = some after ∧ good place before after ⦄ := by
  have written (slice : Slice item) (index : Std.Usize) (value : item) :
      (slice.set index value).val = slice.val.set index.val value := Slice.set_val_eq slice index value
  exact every_place (container := Slice item) (fun slice => slice.val) (fun slice index value => slice.set index value)
    written good body start turn stop

end ShrincsProofs.Rust.Loops
