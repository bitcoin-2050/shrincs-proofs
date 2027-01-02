/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The walk of the chains of a key (`Walk::run` of `src/arm_tweakable.rs`), as Aeneas translated it: all the chains take a
step before any takes the next one, by groups of four, then one to three that are left.
-/
import ShrincsProofs.Rust.ArmSort
import ShrincsProofs.Rust.Returned
import ShrincsProofs.Rust.WholeKeys

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops ShrincsProofs.Rust.ArmOrder
open ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmMessages ShrincsProofs.Rust.ArmNodes ShrincsProofs.Rust.ArmGroups
open ShrincsProofs.Rust.ArmSort ShrincsProofs.Rust.Tails ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.ArmVectors

namespace ShrincsProofs.Rust.ArmWalk

open bitcoin2050_shrincs

/-! ## What is at a place -/

/-- The bytes of the value at a place. -/
def bytesAt (table : Array (Array Arm.Register 4#usize) 9#usize) (place : Nat) : List Nat :=
  ((cell table place).map registerBytes).getD []

/-- The number at a place. -/
def numberAt (table : Array (Array Std.U32 4#usize) 9#usize) (place : Nat) : Nat :=
  ((cell table place).map (·.val)).getD 0

/-- What is hashed at a place at a step: the address, with the number of the chain and the index it has reached, and the
value there. -/
def tailAt (first : List Nat) (sorted : arm_tweakable.SortedChains) (step place : Nat) : List Nat :=
  first ++ (bigEndian 4 (numberAt sorted.words_4 place)
    ++ bigEndian 2 (numberAt sorted.first_index_words place / 2 ^ 16 + step)) ++ bytesAt sorted.values place

/-- The first indexes are bytes, in the high half of a word. -/
def LowIndexes (sorted : arm_tweakable.SortedChains) : Prop :=
  ∀ place, numberAt sorted.first_index_words place ≤ 255 * 2 ^ 16

/-- What a step leaves as it was. -/
def SameWords (before after : arm_tweakable.SortedChains) : Prop :=
  after.words_4 = before.words_4 ∧ after.first_index_words = before.first_index_words ∧ after.places = before.places

/-- The end of the address of a place at a step. -/
theorem end_of_place_spec (sorted : arm_tweakable.SortedChains) (low : LowIndexes sorted) (group lane : Std.Usize)
    (step : Std.U32) (group_low : group.val < 9) (lane_low : lane.val < 4) (step_low : step.val < 16) :
    arm_tweakable.SortedChains.end_of_address sorted group lane step ⦃ ending => (halfBytes ending).drop 10
      = bigEndian 4 (numberAt sorted.words_4 (4 * group.val + lane.val))
        ++ bigEndian 2 (numberAt sorted.first_index_words (4 * group.val + lane.val) / 2 ^ 16 + step.val) ⦄ := by
  have group_is : (4 * group.val + lane.val) / 4 = group.val := by omega
  have lane_is : (4 * group.val + lane.val) % 4 = lane.val := by omega
  obtain ⟨row, number, row_is, number_is, number_there⟩ := cell_there sorted.words_4 (4 * group.val + lane.val) (by omega)
  obtain ⟨row1, index, row1_is, index_is, index_there⟩ :=
    cell_there sorted.first_index_words (4 * group.val + lane.val) (by omega)
  have index_low := low (4 * group.val + lane.val)
  have number_value : numberAt sorted.words_4 (4 * group.val + lane.val) = number.val := by rw [numberAt, number_there]; rfl
  have index_value : numberAt sorted.first_index_words (4 * group.val + lane.val) = index.val := by
    rw [numberAt, index_there]; rfl
  rw [index_value] at index_low
  rw [group_is] at row_is row1_is
  rw [lane_is] at number_is index_is
  unfold arm_tweakable.SortedChains.end_of_address
  simp only [array_read _ _ _ row_is, array_read _ _ _ row1_is, array_read _ _ _ number_is, array_read _ _ _ index_is, bind_ok]
  apply WP.spec_bind (raised_spec step (by omega))
  intro raised raised_is
  step as ⟨ word, word_is ⟩
  apply WP.spec_mono (last_three_halves_spec number word)
  intro ending ending_is
  rw [ending_is, number_value, index_value, word_is, raised_is]
  congr 2
  omega

/-! ## The last group -/

/-- What becomes of the values when one group is written: only its first `count` places may change. -/
theorem bytesAt_of_row_set (table : Array (Array Arm.Register 4#usize) 9#usize) (group : Std.Usize) (low : group.val < 9)
    (row after : Array Arm.Register 4#usize) (row_is : table.val[group.val]? = some row) (good : Nat → List Nat) (count : Nat)
    (after_are : ∀ lane, lane < 4 → ∃ value, after.val[lane]? = some value ∧
      if lane < count then registerBytes value = good (4 * group.val + lane) else row.val[lane]? = some value)
    (place : Nat) :
    bytesAt (table.set group after) place = if place / 4 = group.val ∧ place % 4 < count then good place
      else bytesAt table place := by
  rw [bytesAt, cell_of_row_set _ _ _ low]
  by_cases same : place / 4 = group.val
  · obtain ⟨value, value_is, value_good⟩ := after_are (place % 4) (by omega)
    rw [ite_eq_left same, value_is]
    by_cases first : place % 4 < count
    · rw [ite_eq_left ⟨same, first⟩]
      rw [ite_eq_left first, show 4 * group.val + place % 4 = place by omega] at value_good
      exact value_good
    · rw [ite_eq_right (fun both => first both.2), bytesAt, cell, same, row_is]
      rw [ite_eq_right first] at value_good
      simp only [Option.bind_some, value_good]
  · rw [ite_eq_right same, ite_eq_right (fun both => same both.1), bytesAt]

theorem step_last_group_spec (sorted : arm_tweakable.SortedChains) (low : LowIndexes sorted) (head : arm_hashes.Head)
    (start : HashWords) (first : List Nat) (good : HeadOf start first head) (first_length : first.length = 16)
    (step : Std.U32) (step_low : step.val < 16) (group count : Std.Usize) (group_low : group.val < 9)
    (some_left : 0 < count.val) (count_low : count.val < 4) :
    arm_tweakable.SortedChains.step_last_group sorted head step group count ⦃ after => SameWords sorted after ∧
      ∀ place, bytesAt after.values place = if place / 4 = group.val ∧ place % 4 < count.val
        then tailHash start (tailAt first sorted step.val place) else bytesAt sorted.values place ⦄ := by
  have row_is := List.getElem?_eq_getElem (l := sorted.values.val) (i := group.val) (by simpa using group_low)
  obtain ⟨v0, v1, v2, v3, row_made⟩ := four_elements (sorted.values.val[group.val]'(by simpa using group_low))
  rw [row_made] at row_is
  have value_at (lane : Nat) (value : Arm.Register) (lane_low : lane < 4)
      (value_is : (Array.make 4#usize [v0, v1, v2, v3]).val[lane]? = some value) :
      bytesAt sorted.values (4 * group.val + lane) = registerBytes value := by
    rw [bytesAt, cell_in_row _ _ _ _ row_is lane_low, value_is]; rfl
  have ends := end_of_place_spec sorted low group
  unfold arm_tweakable.SortedChains.step_last_group
  simp only [array_read _ _ _ row_is, bind_ok, read_place [v0, v1, v2, v3] _ 0#usize v0 rfl,
    read_place [v0, v1, v2, v3] _ 1#usize v1 rfl, read_place [v0, v1, v2, v3] _ 2#usize v2 rfl,
    read_place [v0, v1, v2, v3] _ 3#usize v3 rfl]
  apply WP.spec_bind (ends 0#usize step group_low (by decide) step_low)
  intro end0 end0_is
  have written (after : Array Arm.Register 4#usize)
      (after_are : ∀ lane, lane < 4 → ∃ value, after.val[lane]? = some value ∧ if lane < count.val
        then registerBytes value = tailHash start (tailAt first sorted step.val (4 * group.val + lane))
        else (Array.make 4#usize [v0, v1, v2, v3]).val[lane]? = some value) :
      (do let values ← Array.update sorted.values group after; ok { sorted with values := values })
        ⦃ after => SameWords sorted after ∧ ∀ place, bytesAt after.values place
          = if place / 4 = group.val ∧ place % 4 < count.val then tailHash start (tailAt first sorted step.val place)
            else bytesAt sorted.values place ⦄ := by
    simp only [array_write _ _ _ _ row_is, bind_ok, WP.spec_ok]
    exact ⟨⟨rfl, rfl, rfl⟩, bytesAt_of_row_set _ _ group_low _ _ row_is _ _ after_are⟩
  refine WP.spec_bind (Pₘ := fun after : Array Arm.Register 4#usize => ∀ lane, lane < 4 → ∃ value,
    after.val[lane]? = some value ∧ if lane < count.val
      then registerBytes value = tailHash start (tailAt first sorted step.val (4 * group.val + lane))
      else (Array.make 4#usize [v0, v1, v2, v3]).val[lane]? = some value) ?_ written
  rcases (by omega : count.val = 1 ∨ count.val = 2 ∨ count.val = 3) with one | two | three
  · simp only [one]
    apply WP.spec_bind (hash_values_spec head start first good first_length (Array.make 1#usize [end0])
      (Array.make 1#usize [v0]) (fun lane => tailAt first sorted step.val (4 * group.val + lane)) ?tails)
    case tails =>
      intro lane ending value ending_is value_is
      have lane_low : lane < 1 := by simpa using (List.getElem?_eq_some_iff.mp value_is).1
      obtain rfl : lane = 0 := by omega
      cases ending_is
      cases value_is
      rw [tailAt, value_at 0 v0 (by decide) rfl, end0_is]
      rfl
    intro outputs outputs_are
    have o0_is := List.getElem?_eq_getElem (l := outputs.val) (i := 0) (by simp)
    simp only [array_read outputs 0#usize _ o0_is, bind_ok, WP.spec_ok]
    intro lane lane_low
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, outputs_are 0 _ o0_is⟩
    · exact ⟨v1, rfl, rfl⟩
    · exact ⟨v2, rfl, rfl⟩
    · exact ⟨v3, rfl, rfl⟩
  · simp only [two]
    apply WP.spec_bind (ends 1#usize step group_low (by decide) step_low)
    intro end1 end1_is
    apply WP.spec_bind (hash_values_spec head start first good first_length (Array.make 2#usize [end0, end1])
      (Array.make 2#usize [v0, v1]) (fun lane => tailAt first sorted step.val (4 * group.val + lane)) ?tails)
    case tails =>
      intro lane ending value ending_is value_is
      have lane_low : lane < 2 := by simpa using (List.getElem?_eq_some_iff.mp value_is).1
      rcases (by omega : lane = 0 ∨ lane = 1) with rfl | rfl
      · cases ending_is
        cases value_is
        rw [tailAt, value_at 0 v0 (by decide) rfl, end0_is]
        rfl
      · cases ending_is
        cases value_is
        rw [tailAt, value_at 1 v1 (by decide) rfl, end1_is]
        rfl
    intro outputs outputs_are
    have o0_is := List.getElem?_eq_getElem (l := outputs.val) (i := 0) (by simp)
    have o1_is := List.getElem?_eq_getElem (l := outputs.val) (i := 1) (by simp)
    simp only [array_read outputs 0#usize _ o0_is, array_read outputs 1#usize _ o1_is, bind_ok, WP.spec_ok]
    intro lane lane_low
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, outputs_are 0 _ o0_is⟩
    · exact ⟨_, rfl, outputs_are 1 _ o1_is⟩
    · exact ⟨v2, rfl, rfl⟩
    · exact ⟨v3, rfl, rfl⟩
  · simp only [three]
    apply WP.spec_bind (ends 1#usize step group_low (by decide) step_low)
    intro end1 end1_is
    apply WP.spec_bind (ends 2#usize step group_low (by decide) step_low)
    intro end2 end2_is
    apply WP.spec_bind (hash_values_spec head start first good first_length (Array.make 3#usize [end0, end1, end2])
      (Array.make 3#usize [v0, v1, v2]) (fun lane => tailAt first sorted step.val (4 * group.val + lane)) ?tails)
    case tails =>
      intro lane ending value ending_is value_is
      have lane_low : lane < 3 := by simpa using (List.getElem?_eq_some_iff.mp value_is).1
      rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2) with rfl | rfl | rfl
      · cases ending_is
        cases value_is
        rw [tailAt, value_at 0 v0 (by decide) rfl, end0_is]
        rfl
      · cases ending_is
        cases value_is
        rw [tailAt, value_at 1 v1 (by decide) rfl, end1_is]
        rfl
      · cases ending_is
        cases value_is
        rw [tailAt, value_at 2 v2 (by decide) rfl, end2_is]
        rfl
    intro outputs outputs_are
    have o0_is := List.getElem?_eq_getElem (l := outputs.val) (i := 0) (by simp)
    have o1_is := List.getElem?_eq_getElem (l := outputs.val) (i := 1) (by simp)
    have o2_is := List.getElem?_eq_getElem (l := outputs.val) (i := 2) (by simp)
    simp only [array_read outputs 0#usize _ o0_is, array_read outputs 1#usize _ o1_is, array_read outputs 2#usize _ o2_is, bind_ok, WP.spec_ok]
    intro lane lane_low
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, outputs_are 0 _ o0_is⟩
    · exact ⟨_, rfl, outputs_are 1 _ o1_is⟩
    · exact ⟨_, rfl, outputs_are 2 _ o2_is⟩
    · exact ⟨v3, rfl, rfl⟩

/-! ## The whole groups -/

/-- A group whose word 4 holds the numbers of its four chains. -/
def GroupReady (head : arm_hashes.Head) (sorted : arm_tweakable.SortedChains) (place : Nat) (group : arm_hashes.Group) :
    Prop :=
  ∃ word4, GroupOf head word4 group ∧
    ∀ lane, lane < 4 → (Arm.word word4 lane).toNat = numberAt sorted.words_4 (4 * place + lane)

/-- The indexes that the four chains of a group have reached at a step, in the high halves of the words. -/
def IndexReady (sorted : arm_tweakable.SortedChains) (step place : Nat) (index : Arm.Register) : Prop :=
  ∀ lane, lane < 4 → (Arm.word index lane).toNat = numberAt sorted.first_index_words (4 * place + lane) + step * 2 ^ 16

theorem highHalf_value (word : Word) : (highHalf word).toNat = word.toNat / 2 ^ 16 := by
  have small := word.isLt
  rw [highHalf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bytesAt_lane (table : Array (Array Arm.Register 4#usize) 9#usize) (group lane : Nat)
    (row : Array Arm.Register 4#usize) (row_is : table.val[group]? = some row) (low : lane < 4) (value : Arm.Register)
    (value_is : row.val[lane]? = some value) : bytesAt table (4 * group + lane) = registerBytes value := by
  rw [bytesAt, cell_in_row _ _ _ _ row_is low, value_is]; rfl

/-- **The groups whose four chains still walk take a step**, and their indexes go to the next one. -/
theorem whole_groups_spec (sorted : arm_tweakable.SortedChains) (low : LowIndexes sorted) (head : arm_hashes.Head)
    (start : HashWords) (first : List Nat) (good : HeadOf start first head) (first_length : first.length = 16)
    (groups : Array arm_hashes.Group 9#usize) (indexes : Array Arm.Register 9#usize) (step : Nat) (step_low : step < 16)
    (wholeGroups : Std.Usize) (few : wholeGroups.val ≤ 9)
    (groups_ready : ∀ place, place < wholeGroups.val → ∃ group, groups.val[place]? = some group ∧ GroupReady head sorted place group)
    (indexes_ready : ∀ place, place < wholeGroups.val → ∃ index, indexes.val[place]? = some index ∧ IndexReady sorted step place index) :
    arm_tweakable.Walk.run_loop1_loop0 head sorted groups indexes wholeGroups 0#usize ⦃ result =>
      SameWords sorted result.1 ∧
      (∀ place, bytesAt result.1.values place = if place / 4 < wholeGroups.val then tailHash start (tailAt first sorted step place)
        else bytesAt sorted.values place) ∧
      ∀ place, place < wholeGroups.val → ∃ index, result.2.val[place]? = some index ∧ IndexReady sorted (step + 1) place index ⦄ := by
  unfold arm_tweakable.Walk.run_loop1_loop0
  apply loop.spec_decr_nat
    (fun (state : arm_tweakable.SortedChains × Array Arm.Register 9#usize × Std.Usize) => wholeGroups.val - state.2.2.val)
    (fun state => state.2.2.val ≤ wholeGroups.val ∧ SameWords sorted state.1 ∧
      (∀ place, bytesAt state.1.values place = if place / 4 < state.2.2.val then tailHash start (tailAt first sorted step place)
        else bytesAt sorted.values place) ∧
      ∀ place, place < wholeGroups.val → ∃ index, state.2.1.val[place]? = some index ∧
        IndexReady sorted (if place < state.2.2.val then step + 1 else step) place index)
  · rintro ⟨current, currentIndexes, number⟩ ⟨before, same, values_are, indexes_are⟩
    dsimp only at before same values_are indexes_are ⊢
    unfold arm_tweakable.Walk.run_loop1_loop0.body
    by_cases inside : number.val < wholeGroups.val
    · have below : number < wholeGroups := by scalar_tac
      have row_is := List.getElem?_eq_getElem (l := current.values.val) (i := number.val) (by simp; omega)
      set row := current.values.val[number.val]'(by simp; omega)
      obtain ⟨group, group_is, word4, group_good, numbers_are⟩ := groups_ready number.val inside
      obtain ⟨index, index_is, index_good⟩ := indexes_are number.val inside
      rw [ite_eq_right (by omega)] at index_good
      have indexes_low (lane : Nat) := low (4 * number.val + lane)
      simp only [below, ↓reduceIte, array_read_mut _ _ _ row_is, array_read _ _ _ group_is, array_read _ _ _ index_is, bind_ok,
        uncurry_apply_pair]
      apply WP.spec_bind (hash_four_values_spec head start first good first_length group word4 index group_good row
        (fun lane => tailAt first sorted step (4 * number.val + lane)) ?tails)
      case tails =>
        intro lane value lane_low value_is
        have here := values_are (4 * number.val + lane)
        rw [ite_eq_right (by omega), bytesAt_lane _ _ _ _ row_is lane_low _ value_is] at here
        rw [tailAt, numbers_are lane lane_low, highHalf_value, index_good lane lane_low, ← here,
          Nat.add_mul_div_right _ _ (by decide)]
      intro after after_are
      obtain ⟨one, one_is, one_value⟩ := value_of_spec (raised_spec 1#u32 (by decide))
      simp only [one_is, bind_ok]
      apply WP.spec_bind (repeated_each one); intro ones ones_are
      apply WP.spec_bind (sum_each index ones); intro nextIndex nextIndex_is
      obtain ⟨next, next_is, next_value⟩ := next_index number wholeGroups inside
      simp only [array_write _ _ _ _ index_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, same, fun place => ?_, fun place place_low => ?_⟩, by omega⟩
      · refine (bytesAt_of_row_set current.values number (by omega) row after row_is
          (fun place => tailHash start (tailAt first sorted step place)) 4 (fun lane lane_low => ?_) place).trans ?_
        · have there := List.getElem?_eq_getElem (l := after.val) (i := lane) (by simpa using lane_low)
          refine ⟨_, there, ?_⟩
          rw [ite_eq_left lane_low]
          exact after_are lane _ there
        · rw [values_are, next_value]
          split_ifs <;> first | rfl | omega
      · rw [Array.set_val_eq, List.getElem?_set]
        by_cases here : place = number.val
        · subst here
          rw [ite_eq_left rfl, ite_eq_left (by simp; omega), ite_eq_left (by omega)]
          refine ⟨_, rfl, fun lane lane_low => ?_⟩
          have one_word : one.bv.toNat = 2 ^ 16 := by rw [show one.bv.toNat = one.val from rfl, one_value]; rfl
          have index_low := indexes_low lane
          rw [nextIndex_is lane lane_low]
          beta_reduce
          rw [ones_are lane lane_low, BitVec.toNat_add, index_good lane lane_low, one_word]
          omega
        · rw [ite_eq_right (fun equal => here equal.symm)]
          obtain ⟨other, other_is, other_good⟩ := indexes_are place place_low
          refine ⟨other, other_is, ?_⟩
          by_cases done : place < number.val
          · rw [ite_eq_left done] at other_good
            rw [ite_eq_left (by omega)]
            exact other_good
          · rw [ite_eq_right done] at other_good
            rw [ite_eq_right (by omega)]
            exact other_good
    · have not_below : ¬ number < wholeGroups := by scalar_tac
      have all : number.val = wholeGroups.val := by omega
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      rw [all] at values_are indexes_are
      refine ⟨same, values_are, fun place place_low => ?_⟩
      have here := indexes_are place place_low
      rwa [ite_eq_left place_low] at here
  · exact ⟨by simp, ⟨rfl, rfl, rfl⟩, fun place => (ite_eq_right (by simp)).symm, fun place place_low => by
      rw [ite_eq_right (by simp)]
      exact indexes_ready place place_low⟩

/-! ## Every step -/

theorem SameWords.trans {one two three : arm_tweakable.SortedChains} (first : SameWords one two) (second : SameWords two three) :
    SameWords one three :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

theorem SameWords.low {before after : arm_tweakable.SortedChains} (same : SameWords before after) (low : LowIndexes before) :
    LowIndexes after := by
  rw [LowIndexes, same.2.1]; exact low

theorem SameWords.group_ready {before after : arm_tweakable.SortedChains} (same : SameWords before after)
    (head : arm_hashes.Head) (place : Nat) (group : arm_hashes.Group) :
    GroupReady head after place group = GroupReady head before place group := by
  simp only [GroupReady, same.1]

theorem SameWords.index_ready {before after : arm_tweakable.SortedChains} (same : SameWords before after) (step place : Nat)
    (index : Arm.Register) : IndexReady after step place index = IndexReady before step place index := by
  simp only [IndexReady, same.2.1]

/-- **One step of every chain that still walks**: those of the first `count` places. -/
theorem one_step_spec (sorted : arm_tweakable.SortedChains) (low : LowIndexes sorted) (head : arm_hashes.Head)
    (start : HashWords) (first : List Nat) (good : HeadOf start first head) (first_length : first.length = 16)
    (groups : Array arm_hashes.Group 9#usize) (indexes : Array Arm.Register 9#usize) (step : Std.U32) (step_low : step.val < 16)
    (count wholeGroups lanes : Std.Usize) (few : count.val ≤ 35) (whole_is : wholeGroups.val = count.val / 4)
    (lanes_is : lanes.val = count.val % 4)
    (groups_ready : ∀ place, place < count.val / 4 → ∃ group, groups.val[place]? = some group ∧ GroupReady head sorted place group)
    (indexes_ready : ∀ place, place < count.val / 4 → ∃ index, indexes.val[place]? = some index ∧
      IndexReady sorted step.val place index) :
    ∃ whole nextIndexes after,
      arm_tweakable.Walk.run_loop1_loop0 head sorted groups indexes wholeGroups 0#usize = ok (whole, nextIndexes) ∧
      (if lanes.val = 0 then ok whole else arm_tweakable.SortedChains.step_last_group whole head step wholeGroups lanes)
        = ok after ∧
      SameWords sorted after ∧
      (∀ place, bytesAt after.values place = if place < count.val then tailHash start (tailAt first sorted step.val place)
        else bytesAt sorted.values place) ∧
      ∀ place, place < count.val / 4 → ∃ index, nextIndexes.val[place]? = some index ∧
        IndexReady sorted (step.val + 1) place index := by
  rw [← whole_is] at groups_ready indexes_ready ⊢
  obtain ⟨⟨whole, nextIndexes⟩, whole_done, same, whole_are, indexes_are⟩ := value_of_spec (whole_groups_spec sorted low head
    start first good first_length groups indexes step.val step_low wholeGroups (by omega) groups_ready indexes_ready)
  dsimp only at same whole_are indexes_are
  refine ⟨whole, nextIndexes, ?_⟩
  by_cases none : lanes.val = 0
  · refine ⟨whole, whole_done, ite_eq_left none, same, fun place => ?_, indexes_are⟩
    rw [whole_are place]
    split_ifs <;> first | rfl | omega
  · obtain ⟨after, after_is, last_same, last_are⟩ := value_of_spec (step_last_group_spec whole (same.low low) head start first
      good first_length step step_low wholeGroups lanes (by omega) (by omega) (by omega))
    refine ⟨after, whole_done, by rw [ite_eq_right none, after_is], same.trans last_same, fun place => ?_, indexes_are⟩
    rw [last_are place]
    by_cases last : place / 4 = wholeGroups.val ∧ place % 4 < lanes.val
    · rw [ite_eq_left last, ite_eq_left (by omega), tailAt, tailAt, same.1, same.2.1, whole_are place,
        ite_eq_right (by omega)]
    · rw [ite_eq_right last, whole_are place]
      split_ifs <;> first | rfl | omega

/-- The address of a step, from its first sixteen bytes and the words of a place. -/
theorem address_of_place (keyAddress : List Nat) (no_chain : (keyAddress.drop 14).take 2 = [0, 0]) (chain index : Nat)
    (chain_low : chain < 2 ^ 16) (index_low : index < 2 ^ 16) :
    keyAddress.take 16 ++ (bigEndian 4 (chain * 2 ^ 16) ++ bigEndian 2 index) = ChainOrder.stepAddress keyAddress chain index := by
  have cut : keyAddress.take 16 = keyAddress.take 14 ++ [0, 0] := by
    rw [← no_chain, show 16 = 14 + 2 from rfl, List.take_add]
  have zero : bigEndian 2 0 = [0, 0] := by decide
  have raised := bigEndian_halves chain 0 (by decide) chain_low
  have low (value : Nat) (small : value < 2 ^ 16) := bigEndian_halves 0 value small (by decide)
  rw [Nat.add_zero] at raised
  simp only [Nat.zero_mul, Nat.zero_add] at low
  rw [ChainOrder.stepAddress, cut, raised, low chain chain_low, low index index_low, zero]
  simp only [List.append_assoc]

theorem multiple_of_four (count : Std.Usize) :
    core.num.Usize.is_multiple_of count arm_hashes.LANES = ok (decide (count.val % 4 = 0)) := by
  rw [← lanes_are]
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
  congr 1

/-- What the chains are after some turns: each has made its steps, as far as it has some. -/
def WalkedAt (start : HashWords) (keyAddress : List Nat) (chains : Nat) (steps starts : Nat → Nat) (values : Nat → List Nat)
    (turns : Nat) (table : Array (Array Arm.Register 4#usize) 9#usize) : Prop :=
  ∀ chain, chain < chains → bytesAt table (placeOf chains steps chain)
    = WholeKeys.walkedFrom start keyAddress chain (starts chain) (values chain) (min turns (steps chain))

/-- **All the steps of all the chains.** -/
theorem every_step_spec (sorted : arm_tweakable.SortedChains) (low : LowIndexes sorted) (head : arm_hashes.Head)
    (start : HashWords) (keyAddress : List Nat) (key_length : keyAddress.length = 22)
    (no_chain : (keyAddress.drop 14).take 2 = [0, 0]) (good : HeadOf start (keyAddress.take 16) head)
    (groups : Array arm_hashes.Group 9#usize) (indexes : Array Arm.Register 9#usize) (walking : Array Std.U8 17#usize)
    (chains : Nat) (few : chains ≤ 35) (steps starts : Nat → Nat) (values : Nat → List Nat)
    (steps_low : ∀ chain, steps chain < 16) (starts_low : ∀ chain, chain < chains → starts chain ≤ 255)
    (walking_are : ∀ least, least ≤ 16 → byteIn walking.val least = makingAtLeast chains steps least)
    (numbers_are : ∀ chain, chain < chains → numberAt sorted.words_4 (placeOf chains steps chain) = chain * 2 ^ 16)
    (starts_are : ∀ chain, chain < chains →
      numberAt sorted.first_index_words (placeOf chains steps chain) = starts chain * 2 ^ 16)
    (values_are : WalkedAt start keyAddress chains steps starts values 0 sorted.values)
    (groups_ready : ∀ place, place < makingAtLeast chains steps 1 / 4 → ∃ group, groups.val[place]? = some group ∧
      GroupReady head sorted place group)
    (indexes_ready : ∀ place, place < makingAtLeast chains steps 1 / 4 → ∃ index, indexes.val[place]? = some index ∧
      IndexReady sorted 0 place index) :
    arm_tweakable.Walk.run_loop1 head walking sorted groups indexes 0#usize 0#u32 ⦃ result =>
      SameWords sorted result.1 ∧ WalkedAt start keyAddress chains steps starts values 16 result.1.values ∧
      result.2.val = ((List.range chains).map steps).sum ⦄ := by
  have first_length : (keyAddress.take 16).length = 16 := by simp [key_length]
  have walking_length : walking.val.length = 17 := by simp
  unfold arm_tweakable.Walk.run_loop1
  apply loop.spec_decr_nat
    (fun (state : arm_tweakable.SortedChains × Array Arm.Register 9#usize × Std.Usize × Std.U32) => 16 - state.2.2.2.val)
    (fun state => state.2.2.2.val ≤ 16 ∧ SameWords sorted state.1 ∧
      WalkedAt start keyAddress chains steps starts values state.2.2.2.val state.1.values ∧
      state.2.2.1.val = ((List.range state.2.2.2.val).map fun step => makingAtLeast chains steps (step + 1)).sum ∧
      state.2.2.1.val ≤ state.2.2.2.val * 35 ∧
      ∀ place, place < makingAtLeast chains steps (state.2.2.2.val + 1) / 4 → ∃ index, state.2.1.val[place]? = some index ∧
        IndexReady sorted state.2.2.2.val place index)
  · rintro ⟨current, currentIndexes, made, step⟩ ⟨before, same, walked, made_is, made_few, indexes_are⟩
    dsimp only at before same walked made_is made_few indexes_are ⊢
    have looked : arm_tweakable.STEPS_LOOKED_AT.val = 16 := by simp [arm_tweakable.STEPS_LOOKED_AT]
    unfold arm_tweakable.Walk.run_loop1.body
    by_cases inside : step.val < 16
    · have below : step < arm_tweakable.STEPS_LOOKED_AT := by scalar_tac
      simp only [below, ↓reduceIte, lift, bind_ok]
      step as ⟨ above, above_is ⟩
      have above_value : above.val = step.val + 1 := by rw [above_is]; simp
      obtain ⟨count, count_is, count_value⟩ := byteIn_there walking.val above.val (by omega)
      rw [walking_are _ (by omega), above_value] at count_value
      have count_few := makingAtLeast_le (chains := chains) (steps := steps) (step.val + 1)
      have fall := makingAtLeast_falls (chains := chains) (steps := steps) (few := 1) (more := step.val + 1) (by omega)
      have next_fall := makingAtLeast_falls (chains := chains) (steps := steps) (few := step.val + 1)
        (more := step.val + 1 + 1) (by omega)
      simp only [array_read _ _ _ count_is, bind_ok]
      have count_same : (core.convert.num.FromUsizeU8.from count).val = count.val := by simp
      generalize core.convert.num.FromUsizeU8.from count = walkingCount at count_same
      step as ⟨ nextMade, nextMade_is ⟩
      obtain ⟨wholeGroups, lanes, whole_is, lanes_is, whole_value, lanes_value⟩ := group_and_lane walkingCount
      obtain ⟨whole, nextIndexes, after, whole_done, last_done, after_same, after_are, next_are⟩ := one_step_spec current
        (same.low low) head start _ good first_length groups currentIndexes step inside walkingCount wholeGroups lanes (by omega)
        whole_value lanes_value
        (fun place place_low => by
          obtain ⟨group, group_is, ready⟩ := groups_ready place (by omega)
          exact ⟨group, group_is, by rwa [same.group_ready]⟩)
        (fun place place_low => by
          obtain ⟨index, index_is, ready⟩ := indexes_are place (by rw [← count_value, ← count_same]; exact place_low)
          exact ⟨index, index_is, by rwa [same.index_ready]⟩)
      have last_done_as : (do
          let b ← core.num.Usize.is_multiple_of walkingCount arm_hashes.LANES
          if b = true then ok whole
            else do
              let left ← walkingCount % arm_hashes.LANES
              arm_tweakable.SortedChains.step_last_group whole head step wholeGroups left) = ok after := by
        rw [← last_done]
        by_cases none : lanes.val = 0
        · have all_four : core.num.Usize.is_multiple_of walkingCount arm_hashes.LANES = ok true := by
            rw [multiple_of_four, ← lanes_value, none]; rfl
          simp only [all_four, bind_ok, ↓reduceIte, none]
        · have some_left : core.num.Usize.is_multiple_of walkingCount arm_hashes.LANES = ok false := by
            rw [multiple_of_four, ← lanes_value]; simp [none]
          simp only [some_left, bind_ok, Bool.false_eq_true, ↓reduceIte, none, lanes_is]
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (U32.add_spec (x := step) (y := 1#u32) (by scalar_tac))
      have next_step : next.val = step.val + 1 := by simpa using next_value
      have together : (do
          let b ← core.num.Usize.is_multiple_of walkingCount arm_hashes.LANES
          let chains2 ← if b = true then ok whole
            else do
              let left ← walkingCount % arm_hashes.LANES
              arm_tweakable.SortedChains.step_last_group whole head step wholeGroups left
          let step1 ← step + 1#u32
          ok (ControlFlow.cont (β := arm_tweakable.SortedChains × Std.Usize) (chains2, nextIndexes, nextMade, step1)))
          = ok (ControlFlow.cont (after, nextIndexes, nextMade, next)) := by
        obtain ⟨b, b_is, rest⟩ := Returned.first_part last_done_as
        simp only [b_is, bind_ok, rest, next_is]
      simp only [whole_is, bind_ok, whole_done, uncurry_apply_pair]
      rw [together, WP.spec_ok]
      dsimp only
      rw [next_step]
      have made_value : nextMade.val = made.val + count.val := by rw [nextMade_is, count_same]
      refine ⟨by omega, same.trans after_same, fun chain chain_low => ?_, ?_, by omega, fun place place_low => ?_, by omega⟩
      · have place_iff := placeOf_lt_iff (steps := steps) chain_low (step.val + 1)
        have chain_steps := steps_low chain
        have chain_start := starts_low chain chain_low
        rw [after_are, walked chain chain_low, count_same, count_value]
        by_cases walks : step.val + 1 ≤ steps chain
        · rw [ite_eq_left (place_iff.mpr walks), tailAt, same.1, same.2.1, numbers_are chain chain_low,
            starts_are chain chain_low, walked chain chain_low, Nat.mul_div_cancel _ (by decide),
            address_of_place keyAddress no_chain chain _ (by omega) (by omega), Nat.min_eq_left (by omega),
            Nat.min_eq_left walks, WholeKeys.walkedFrom_next]
        · rw [ite_eq_right (fun there => walks (place_iff.mp there)), Nat.min_eq_right (by omega),
            Nat.min_eq_right (by omega)]
      · rw [made_value, made_is, count_value, List.range_succ, List.map_append, List.sum_append]
        simp
      · obtain ⟨index, index_is, ready⟩ := next_are place (by omega)
        exact ⟨index, index_is, by rwa [← same.index_ready]⟩
    · have not_below : ¬ step < arm_tweakable.STEPS_LOOKED_AT := by scalar_tac
      have last : step.val = 16 := by omega
      rw [last] at walked made_is
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      refine ⟨same, walked, ?_⟩
      rw [made_is, sum_of_turns]
      congr 1
      refine List.map_congr_left fun chain _ => Nat.min_eq_right ?_
      have := steps_low chain
      omega
  · exact ⟨by simp, ⟨rfl, rfl, rfl⟩, values_are, by simp, by simp, indexes_ready⟩

/-! ## The whole walk -/

/-- What is in the registers of a slice, as bytes. -/
def registersAt (values : Slice Arm.Register) (place : Nat) : List Nat := ((values.val[place]?).map registerBytes).getD []

/-- The values come back to the places of their chains. -/
theorem back_in_order_spec (sorted : arm_tweakable.SortedChains) (values : Slice Arm.Register) (few : values.length ≤ 35)
    (steps : Nat → Nat)
    (places_are : ∀ chain, chain < values.length → byteIn sorted.places.val chain = placeOf values.length steps chain) :
    arm_tweakable.SortedChains.back_in_order sorted values ⦃ result => result.length = values.length ∧
      ∀ chain, chain < values.length →
        registersAt result chain = bytesAt sorted.values (placeOf values.length steps chain) ⦄ := by
  have most : arm_tweakable.MAX_CHAINS.val = 35 := by simp [arm_tweakable.MAX_CHAINS, params.WOTS_TW_CHAIN_COUNT]
  have values_length : values.val.length = values.length := rfl
  have count_is : (core.cmp.impls.OrdUsize.min (Slice.len values) arm_tweakable.MAX_CHAINS).val = values.length := by
    rw [least_of_two, Slice.len_val, most]; omega
  unfold arm_tweakable.SortedChains.back_in_order arm_tweakable.SortedChains.back_in_order_loop
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdUsize.min (Slice.len values) arm_tweakable.MAX_CHAINS = count at count_is
  apply WP.spec_mono (every_place_of_slice (fun chain _ value =>
    registerBytes value = bytesAt sorted.values (placeOf values.length steps chain)) _ _ ?turn ?stop)
  case turn =>
    intro current index before _ current_is start_is
    have inside : index.val < values.length := (List.getElem?_eq_some_iff.mp start_is).1
    have below : index < count := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index count (by omega)
    obtain ⟨place, place_is, place_value⟩ := byteIn_there sorted.places.val index.val (by simp; omega)
    rw [places_are _ inside] at place_value
    have place_low : placeOf values.length steps index.val < values.length := placeOf_lt inside
    obtain ⟨group, lane, group_is, lane_is, group_value, lane_value⟩ :=
      group_and_lane (core.convert.num.FromUsizeU8.from place)
    rw [show (core.convert.num.FromUsizeU8.from place).val = place.val by simp] at group_value lane_value
    obtain ⟨row, value, row_is, value_is, value_there⟩ := cell_there sorted.values place.val (by omega)
    rw [← group_value] at row_is
    rw [← lane_value] at value_is
    unfold arm_tweakable.SortedChains.back_in_order_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ place_is, lift, bind_ok, group_is, lane_is, array_read _ _ _ row_is,
      array_read _ _ _ value_is, slice_write _ _ _ _ current_is, next_is, WP.spec_ok]
    exact ⟨_, _, rfl, next_value, by rw [← place_value, bytesAt, value_there]; rfl⟩
  case stop =>
    intro current index _ past
    have not_below : ¬ index < count := by scalar_tac
    unfold arm_tweakable.SortedChains.back_in_order_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro result ⟨result_length, result_are⟩
  refine ⟨result_length, fun chain chain_low => ?_⟩
  obtain ⟨value, value_is, good⟩ := result_are chain _ (List.getElem?_eq_getElem chain_low)
  rw [registersAt, value_is, ← good]
  rfl

/-- Four numbers loaded in a register. -/
theorem numbers_loaded (table : Array (Array Std.U32 4#usize) 9#usize) (place : Nat) (row : Array Std.U32 4#usize)
    (row_is : table.val[place]? = some row) : ∃ loaded, arm_vectors.load_words row = ok loaded ∧
      ∀ lane, lane < 4 → (Arm.word loaded lane).toNat = numberAt table (4 * place + lane) := by
  obtain ⟨loaded, loaded_is, words_are⟩ := value_of_spec (ArmRounds.load_words_spec row)
  refine ⟨loaded, loaded_is, fun lane low => ?_⟩
  obtain ⟨n0, n1, n2, n3, rfl⟩ := four_elements row
  simp only [Arm.words, Sha256.wordsOf, Array.make_val, List.map_cons, List.map_nil, List.cons.injEq, and_true] at words_are
  obtain ⟨w0, w1, w2, w3⟩ := words_are
  rw [numberAt, cell_in_row _ _ _ _ row_is low, Array.make_val]
  rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl
  · rw [w0]; rfl
  · rw [w1]; rfl
  · rw [w2]; rfl
  · rw [w3]; rfl

theorem group_made (sorted : arm_tweakable.SortedChains) (head : arm_hashes.Head) (place : Nat) (inside : place < 9) :
    ∃ numbers indexes words4 group indexWords, sorted.words_4.val[place]? = some numbers ∧
      sorted.first_index_words.val[place]? = some indexes ∧ arm_vectors.load_words numbers = ok words4 ∧
      arm_hashes.Group.new head words4 = ok group ∧ arm_vectors.load_words indexes = ok indexWords ∧
      GroupReady head sorted place group ∧ IndexReady sorted 0 place indexWords := by
  have numbers_are := List.getElem?_eq_getElem (l := sorted.words_4.val) (i := place) (by simpa using inside)
  have indexes_are := List.getElem?_eq_getElem (l := sorted.first_index_words.val) (i := place) (by simpa using inside)
  obtain ⟨words4, words4_is, words4_are⟩ := numbers_loaded _ _ _ numbers_are
  obtain ⟨indexWords, indexWords_is, indexWords_are⟩ := numbers_loaded _ _ _ indexes_are
  obtain ⟨group, group_is, group_good⟩ := value_of_spec (group_new_spec head words4)
  exact ⟨_, _, words4, group, indexWords, numbers_are, indexes_are, words4_is, group_is, indexWords_is,
    ⟨words4, group_good, words4_are⟩, fun lane low => by rw [indexWords_are lane low]; simp⟩

/-- The groups that walk whole, and the words of their first indexes, before the first step. -/
theorem groups_made_spec (sorted : arm_tweakable.SortedChains) (head : arm_hashes.Head) (fullGroups : Std.Usize)
    (few : fullGroups.val ≤ 9) (groups : Array arm_hashes.Group 9#usize) (indexes : Array Arm.Register 9#usize)
    (first_ready : ∃ group, groups.val[0]? = some group ∧ GroupReady head sorted 0 group)
    (first_index_ready : ∃ index, indexes.val[0]? = some index ∧ IndexReady sorted 0 0 index) :
    arm_tweakable.Walk.run_loop0 head sorted.words_4 sorted.first_index_words groups indexes fullGroups 1#usize ⦃ result =>
      (∀ place, place < fullGroups.val → ∃ group, result.1.val[place]? = some group ∧ GroupReady head sorted place group) ∧
      ∀ place, place < fullGroups.val → ∃ index, result.2.val[place]? = some index ∧ IndexReady sorted 0 place index ⦄ := by
  unfold arm_tweakable.Walk.run_loop0
  apply loop.spec_decr_nat
    (fun (state : Array arm_hashes.Group 9#usize × Array Arm.Register 9#usize × Std.Usize) => fullGroups.val - state.2.2.val)
    (fun state => (∀ place, place < state.2.2.val → ∃ group, state.1.val[place]? = some group ∧ GroupReady head sorted place group) ∧
      ∀ place, place < state.2.2.val → ∃ index, state.2.1.val[place]? = some index ∧ IndexReady sorted 0 place index)
  · rintro ⟨currentGroups, currentIndexes, number⟩ ⟨groups_are, indexes_are⟩
    dsimp only at groups_are indexes_are ⊢
    unfold arm_tweakable.Walk.run_loop0.body
    by_cases inside : number.val < fullGroups.val
    · have below : number < fullGroups := by scalar_tac
      obtain ⟨numbers, starts, words4, group, indexWords, numbers_are, starts_are, words4_is, group_is, indexWords_is, ready,
        index_ready⟩ := group_made sorted head number.val (by omega)
      have old_group := List.getElem?_eq_getElem (l := currentGroups.val) (i := number.val) (by simp; omega)
      have old_index := List.getElem?_eq_getElem (l := currentIndexes.val) (i := number.val) (by simp; omega)
      obtain ⟨next, next_is, next_value⟩ := next_index number fullGroups inside
      simp only [below, ↓reduceIte, array_read _ _ _ numbers_are, array_read _ _ _ starts_are, words4_is, group_is,
        indexWords_is, array_write _ _ _ _ old_group, array_write _ _ _ _ old_index, next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨fun place place_low => ?_, fun place place_low => ?_⟩, by omega⟩
      · rw [Array.set_val_eq, List.getElem?_set]
        by_cases here : number.val = place
        · subst here
          rw [ite_eq_left rfl, ite_eq_left (by simp; omega)]
          exact ⟨group, rfl, ready⟩
        · rw [ite_eq_right here]
          exact groups_are place (by omega)
      · rw [Array.set_val_eq, List.getElem?_set]
        by_cases here : number.val = place
        · subst here
          rw [ite_eq_left rfl, ite_eq_left (by simp; omega)]
          exact ⟨indexWords, rfl, index_ready⟩
        · rw [ite_eq_right here]
          exact indexes_are place (by omega)
    · have not_below : ¬ number < fullGroups := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      exact ⟨fun place place_low => groups_are place (by omega), fun place place_low => indexes_are place (by omega)⟩
  · have only_first (place : Nat) (low : place < (1#usize).val) : place = 0 := by simpa using low
    exact ⟨fun place low => by rw [only_first place low]; exact first_ready,
      fun place low => by rw [only_first place low]; exact first_index_ready⟩

/-- **The walk of the chains of a key**: each goes from its first index, as many steps as it has to make, and the steps are
counted. -/
theorem walk_run_spec (walk : arm_tweakable.Walk) (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (values : Slice Arm.Register) (few : values.length ≤ 35)
    (starts_enough : values.length ≤ walk.starts.length) (counts_enough : values.length ≤ walk.step_counts.length)
    (no_chain : ((Addresses.addressValues walk.address).drop 14).take 2 = [0, 0]) :
    arm_tweakable.Walk.run walk self values ⦃ result =>
      result.1.val = ((List.range values.length).map (stepsIn walk.step_counts)).sum ∧ result.2.length = values.length ∧
      ∀ chain, chain < values.length → registersAt result.2 chain = WholeKeys.walkedFrom start
        (Addresses.addressValues walk.address) chain (byteIn walk.starts.val chain) (registersAt values chain)
        (stepsIn walk.step_counts chain) ⦄ := by
  have steps_low := stepsIn_lt walk.step_counts
  have key_length := TweakableHashes.addressValues_length walk.address
  unfold arm_tweakable.Walk.run
  apply WP.spec_bind (head_spec self start start_is walk.address)
  intro head good
  simp only
  apply WP.spec_bind (chains_walking_spec walk.step_counts (Slice.len values) (by rw [Slice.len_val]; exact few)
    (by rw [Slice.len_val]; exact counts_enough))
  intro walking walking_are
  rw [Slice.len_val] at walking_are
  apply WP.spec_bind (sorted_new_spec walking values walk.starts walk.step_counts few starts_enough counts_enough walking_are)
  intro sorted order
  have low : LowIndexes sorted := fun place => by
    rw [numberAt]
    cases there : cell sorted.first_index_words place with
    | none => simp
    | some index => exact order.indexes_low place index there
  obtain ⟨numbers, starts, words4, group, indexWords, numbers_are, starts_are, words4_is, group_is, indexWords_is, ready,
    index_ready⟩ := group_made sorted head 0 (by decide)
  obtain ⟨first, first_is, first_value⟩ := byteIn_there walking.val 1 (by simp)
  rw [walking_are 1 (by decide)] at first_value
  have first_few := makingAtLeast_le (chains := values.length) (steps := stepsIn walk.step_counts) 1
  obtain ⟨fullGroups, lanes, full_is, _, full_value, _⟩ := group_and_lane (core.convert.num.FromUsizeU8.from first)
  rw [show (core.convert.num.FromUsizeU8.from first).val = first.val by simp, first_value] at full_value
  simp only [array_read sorted.words_4 0#usize _ numbers_are, array_read sorted.first_index_words 0#usize _ starts_are,
    words4_is, group_is, indexWords_is, array_read walking 1#usize _ first_is, lift, full_is, bind_ok]
  apply WP.spec_bind (groups_made_spec sorted head fullGroups (by omega) _ _
    ⟨group, by rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt (by decide), ready⟩
    ⟨indexWords, by rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt (by decide), index_ready⟩)
  rintro ⟨groups, indexes⟩ ⟨groups_ready, indexes_ready⟩
  dsimp only at groups_ready indexes_ready
  rw [full_value] at groups_ready indexes_ready
  simp only [uncurry_apply_pair]
  have number_of (table : Array (Array Std.U32 4#usize) 9#usize) (place value : Nat)
      (there : (cell table place).map (·.val) = some value) : numberAt table place = value := by
    rw [numberAt, there]; rfl
  apply WP.spec_bind (every_step_spec sorted low head start (Addresses.addressValues walk.address) key_length no_chain good
    groups indexes walking values.length few (stepsIn walk.step_counts) (byteIn walk.starts.val) (registersAt values)
    steps_low (fun chain chain_low => by
      obtain ⟨value, _, value_is⟩ := byteIn_there walk.starts.val chain (lt_of_lt_of_le chain_low starts_enough)
      rw [← value_is]
      scalar_tac)
    walking_are (fun chain chain_low => number_of _ _ _ (order.numbers_are chain chain_low))
    (fun chain chain_low => number_of _ _ _ (order.indexes_are chain chain_low))
    (fun chain chain_low => by
      rw [bytesAt, order.values_are chain chain_low, Nat.zero_min]
      rfl)
    groups_ready indexes_ready)
  rintro ⟨after, made⟩ ⟨same, walked, made_is⟩
  dsimp only at same walked made_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (back_in_order_spec after values few (stepsIn walk.step_counts) (by
    rw [same.2.2]; exact order.places_are))
  rintro result ⟨result_length, result_are⟩
  simp only [WP.spec_ok]
  refine ⟨made_is, result_length, fun chain chain_low => ?_⟩
  have := steps_low chain
  rw [result_are chain chain_low, walked chain chain_low, Nat.min_eq_right (by omega)]

end ShrincsProofs.Rust.ArmWalk
