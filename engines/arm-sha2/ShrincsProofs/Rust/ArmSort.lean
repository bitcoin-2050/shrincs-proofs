/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The chains of a key, put in the order where those that make the most steps come first (`chains_walking` and
`SortedChains::new` of `src/arm_tweakable.rs`), as Aeneas translated them.
-/
import ShrincsProofs.Rust.ArmOrder
import ShrincsProofs.Rust.ArmGroups

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops ShrincsProofs.Rust.ArmOrder

namespace ShrincsProofs.Rust.ArmSort

open bitcoin2050_shrincs

/-! ## Bytes by their place -/

/-- The byte at a place, zero after the end. -/
def byteIn (bytes : List Std.U8) (place : Nat) : Nat := (byteValues bytes).getD place 0

theorem byteIn_there (bytes : List Std.U8) (place : Nat) (inside : place < bytes.length) :
    ∃ value, bytes[place]? = some value ∧ value.val = byteIn bytes place := by
  refine ⟨bytes[place], List.getElem?_eq_getElem inside, ?_⟩
  simp [byteIn, byteValues, inside]

theorem byteIn_set (bytes : List Std.U8) (place other : Nat) (value : Std.U8) (inside : place < bytes.length) :
    byteIn (bytes.set place value) other = if other = place then value.val else byteIn bytes other := by
  simp only [byteIn, byteValues, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set]
  by_cases same : other = place
  · subst same; simp [inside]
  · rw [ite_eq_right (fun equal => same equal.symm), ite_eq_right same]

theorem byteIn_zeros (length : Std.Usize) (place : Nat) : byteIn (Array.repeat length 0#u8).val place = 0 := by
  rw [Array.repeat_val, byteIn, byteValues, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The steps of a chain, as the engine reads them. -/
def stepsIn (counts : Slice Std.U8) (chain : Nat) : Nat := byteIn counts.val chain % 16

theorem least_of_two (one other : Std.Usize) : (core.cmp.impls.OrdUsize.min one other).val = min one.val other.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> scalar_tac

theorem chain_length_is : arm_tweakable.CHAIN_LENGTH.val = 16 := by simp [arm_tweakable.CHAIN_LENGTH]

theorem stepsIn_lt (counts : Slice Std.U8) (chain : Nat) : stepsIn counts chain < 16 := Nat.mod_lt _ (by decide)

/-- How many chains make each number of steps. -/
theorem chains_counted_spec (counts : Slice Std.U8) (count : Std.Usize) (few : count.val ≤ 35)
    (enough : count.val ≤ counts.length) :
    arm_tweakable.chains_walking_loop0 counts (Array.repeat 17#usize 0#u8) count 0#usize ⦃ walking =>
      ∀ steps, steps ≤ 16 → byteIn walking.val steps = sameBefore (stepsIn counts) steps count.val ⦄ := by
  have counts_length : counts.val.length = counts.length := rfl
  unfold arm_tweakable.chains_walking_loop0
  apply loop.spec_decr_nat (fun (state : Array Std.U8 17#usize × Std.Usize) => count.val - state.2.val)
    (fun state => state.2.val ≤ count.val ∧ ∀ steps, steps ≤ 16 →
      byteIn state.1.val steps = sameBefore (stepsIn counts) steps state.2.val)
  · rintro ⟨walking, chain⟩ ⟨low, walking_are⟩
    dsimp only at low walking_are ⊢
    have walking_length : walking.val.length = 17 := by simp
    unfold arm_tweakable.chains_walking_loop0.body
    by_cases inside : chain.val < count.val
    · have below : chain < count := by scalar_tac
      obtain ⟨step, step_is, step_value⟩ := byteIn_there counts.val chain.val (by omega)
      simp only [below, ↓reduceIte, slice_read _ _ _ step_is, lift, bind_ok]
      step as ⟨ place, place_is ⟩
      · rw [chain_length_is]; decide
      have place_value : place.val = stepsIn counts chain.val := by
        rw [place_is, chain_length_is, stepsIn, ← step_value]; simp
      have place_low := stepsIn_lt counts chain.val
      obtain ⟨old, old_is, old_value⟩ := byteIn_there walking.val place.val (by omega)
      rw [walking_are _ (by omega)] at old_value
      have few_before : sameBefore (stepsIn counts) place.val chain.val ≤ chain.val := Nat.count_le _
      simp only [array_read _ _ _ old_is, bind_ok]
      step as ⟨ new, new_is ⟩
      obtain ⟨next, next_is, next_value⟩ := next_index chain count inside
      simp only [array_write _ _ _ _ old_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨by omega, fun steps small => ?_, by omega⟩
      rw [Array.set_val_eq, byteIn_set _ _ _ _ (by omega), next_value, sameBefore_next]
      by_cases same : steps = place.val
      · subst same
        rw [ite_eq_left rfl, ite_eq_left place_value.symm]
        omega
      · rw [ite_eq_right same, ite_eq_right (by omega), walking_are _ small, Nat.add_zero]
    · have not_below : ¬ chain < count := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      rwa [show count.val = chain.val by omega]
  · refine ⟨by simp, fun steps small => ?_⟩
    exact (byteIn_zeros _ steps).trans (Nat.count_zero _).symm

/-- From the number of chains of each number of steps to that of at least as many. -/
theorem counts_summed_spec (counts : Slice Std.U8) (count : Nat) (few : count ≤ 35) (walking : Array Std.U8 17#usize)
    (walking_are : ∀ steps, steps ≤ 16 → byteIn walking.val steps = sameBefore (stepsIn counts) steps count) :
    arm_tweakable.chains_walking_loop1 walking arm_tweakable.CHAIN_LENGTH ⦃ walking => ∀ least, least ≤ 16 →
      byteIn walking.val least = makingAtLeast count (stepsIn counts) least ⦄ := by
  unfold arm_tweakable.chains_walking_loop1
  apply loop.spec_decr_nat (fun (state : Array Std.U8 17#usize × Std.Usize) => state.2.val)
    (fun state => state.2.val ≤ 16 ∧ ∀ steps, steps ≤ 16 → byteIn state.1.val steps
      = if state.2.val ≤ steps then makingAtLeast count (stepsIn counts) steps
        else sameBefore (stepsIn counts) steps count)
  · rintro ⟨walking, steps⟩ ⟨low, walking_are⟩
    dsimp only at low walking_are ⊢
    have walking_length : walking.val.length = 17 := by simp
    unfold arm_tweakable.chains_walking_loop1.body
    by_cases some_left : 0 < steps.val
    · have below : steps > 0#usize := by scalar_tac
      simp only [below, ↓reduceIte]
      step as ⟨ before, before_is ⟩
      step as ⟨ after, after_is ⟩
      obtain ⟨above, above_is, above_value⟩ := byteIn_there walking.val after.val (by omega)
      obtain ⟨here, here_is, here_value⟩ := byteIn_there walking.val before.val (by omega)
      rw [walking_are _ (by omega), ite_eq_left (by omega)] at above_value
      rw [walking_are _ (by omega), ite_eq_right (by omega)] at here_value
      have split := makingAtLeast_split (chains := count) (steps := stepsIn counts) before.val
      have most := makingAtLeast_le (chains := count) (steps := stepsIn counts) before.val
      rw [show after.val = before.val + 1 by omega] at above_value
      simp only [array_read _ _ _ above_is, array_read _ _ _ here_is, bind_ok]
      step as ⟨ new, new_is ⟩
      simp only [array_write _ _ _ _ here_is, bind_ok, WP.spec_ok]
      refine ⟨by omega, fun least small => ?_, by omega⟩
      rw [Array.set_val_eq, byteIn_set _ _ _ _ (by omega)]
      by_cases same : least = before.val
      · subst same
        rw [ite_eq_left rfl, ite_eq_left le_rfl]
        omega
      · rw [ite_eq_right same, walking_are _ small]
        by_cases after_before : before.val ≤ least
        · rw [ite_eq_left (by omega), ite_eq_left after_before]
        · rw [ite_eq_right (by omega), ite_eq_right after_before]
    · have not_below : ¬ steps > 0#usize := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      intro least small
      rw [walking_are _ small, ite_eq_left (by omega)]
  · refine ⟨by rw [chain_length_is], fun steps small => ?_⟩
    dsimp only
    rw [walking_are _ small, chain_length_is]
    split
    · have all : steps = 16 := by omega
      subst all
      have split := makingAtLeast_split (chains := count) (steps := stepsIn counts) 16
      rw [makingAtLeast_none 16 fun chain _ => stepsIn_lt counts chain] at split ⊢
      omega
    · rfl

/-- **How many chains make at least each number of steps.** -/
theorem chains_walking_spec (counts : Slice Std.U8) (count : Std.Usize) (few : count.val ≤ 35)
    (enough : count.val ≤ counts.length) :
    arm_tweakable.chains_walking counts count ⦃ walking => ∀ least, least ≤ 16 →
      byteIn walking.val least = makingAtLeast count.val (stepsIn counts) least ⦄ := by
  have smallest : core.cmp.impls.OrdUsize.min count (Slice.len counts) = count :=
    UScalar.eq_of_val_eq (by rw [least_of_two, Slice.len_val]; omega)
  unfold arm_tweakable.chains_walking
  simp only [smallest, lift, bind_ok]
  exact WP.spec_bind (chains_counted_spec counts count few enough) fun walking walking_are =>
    counts_summed_spec counts count.val few walking walking_are

/-! ## Values by groups of four -/

/-- The value at a place, when the values are in nine groups of four. -/
def cell {item : Type} (table : Array (Array item 4#usize) 9#usize) (place : Nat) : Option item :=
  table.val[place / 4]?.bind fun row => row.val[place % 4]?

theorem cell_there {item : Type} (table : Array (Array item 4#usize) 9#usize) (place : Nat) (inside : place < 36) :
    ∃ row value, table.val[place / 4]? = some row ∧ row.val[place % 4]? = some value ∧ cell table place = some value := by
  have row_is := List.getElem?_eq_getElem (l := table.val) (i := place / 4) (by simp; omega)
  have value_is := List.getElem?_eq_getElem (l := (table.val[place / 4]'(by simp; omega)).val) (i := place % 4)
    (by simp; omega)
  exact ⟨_, _, row_is, value_is, by rw [cell, row_is]; exact value_is⟩

theorem cell_in_row {item : Type} (table : Array (Array item 4#usize) 9#usize) (group lane : Nat)
    (row : Array item 4#usize) (row_is : table.val[group]? = some row) (low : lane < 4) :
    cell table (4 * group + lane) = row.val[lane]? := by
  rw [cell, show (4 * group + lane) / 4 = group by omega, show (4 * group + lane) % 4 = lane by omega, row_is]
  rfl

theorem cell_of_row_set {item : Type} (table : Array (Array item 4#usize) 9#usize) (group : Std.Usize)
    (row : Array item 4#usize) (low : group.val < 9) (other : Nat) :
    cell (table.set group row) other = if other / 4 = group.val then row.val[other % 4]? else cell table other := by
  have inside : group.val < table.val.length := by simpa using low
  simp only [cell, Array.set_val_eq, List.getElem?_set]
  by_cases same : other / 4 = group.val
  · rw [ite_eq_left same, ite_eq_left same.symm, ite_eq_left inside]
    rfl
  · rw [ite_eq_right same, ite_eq_right (fun equal => same equal.symm)]

theorem cell_set {item : Type} (table : Array (Array item 4#usize) 9#usize) (group lane : Std.Usize)
    (row : Array item 4#usize) (value : item) (place : Nat) (inside : place < 36) (group_is : group.val = place / 4)
    (lane_is : lane.val = place % 4) (row_is : table.val[place / 4]? = some row) (other : Nat) :
    cell (table.set group (row.set lane value)) other = if other = place then some value else cell table other := by
  rw [cell_of_row_set _ _ _ (by omega), group_is, Array.set_val_eq, List.getElem?_set, lane_is]
  by_cases same : other = place
  · subst same
    simp only [↓reduceIte]
    rw [ite_eq_left (by simp; omega)]
  · rw [ite_eq_right same]
    by_cases same_group : other / 4 = place / 4
    · rw [ite_eq_left same_group, ite_eq_right (by omega), cell, same_group, row_is]
      rfl
    · rw [ite_eq_right same_group]

theorem cell_repeated {item : Type} (value : item) (place : Nat) (inside : place < 36) :
    cell (Array.repeat 9#usize (Array.repeat 4#usize value)) place = some value := by
  simp only [cell, Array.repeat_val]
  rw [List.getElem?_replicate_of_lt (by simp; omega)]
  simp only [Option.bind_some, Array.repeat_val]
  exact List.getElem?_replicate_of_lt (by simp; omega)

theorem lanes_are : arm_hashes.LANES.val = 4 := by simp [arm_hashes.LANES, arm_vectors.WORDS_PER_VECTOR]

/-- The group of a place, and its lane there. -/
theorem group_and_lane (place : Std.Usize) : ∃ group lane : Std.Usize, place / arm_hashes.LANES = ok group ∧
    place % arm_hashes.LANES = ok lane ∧ group.val = place.val / 4 ∧ lane.val = place.val % 4 := by
  have some_lanes : arm_hashes.LANES.val ≠ 0 := by rw [lanes_are]; decide
  obtain ⟨group, group_is, group_value⟩ := value_of_spec (Usize.div_spec place some_lanes)
  obtain ⟨lane, lane_is, lane_value⟩ := value_of_spec (Usize.rem_spec place some_lanes)
  exact ⟨group, lane, group_is, lane_is, by rw [group_value, lanes_are], by rw [lane_value, lanes_are]⟩

/-! ## The chains in order -/

/-- A number moved into the high half of a word. -/
theorem raised_spec (value : Std.U32) (small : value.val < 2 ^ 16) :
    value <<< arm_tweakable.HIGH_HALF ⦃ raised => raised.val = value.val * 2 ^ 16 ⦄ := by
  have shifted : value <<< arm_tweakable.HIGH_HALF = ok ⟨value.bv <<< (16 : Nat)⟩ := by
    simp only [arm_tweakable.HIGH_HALF]
    rfl
  rw [shifted, WP.spec_ok]
  change (value.bv <<< (16 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by change value.val * 2 ^ 16 < 2 ^ 32; omega)

/-- What is kept of the first `chain` chains: each is at its place, with its number and its first index, both in the
high half of a word. -/
structure InOrder (values : Slice Arm.Register) (starts : Slice Std.U8) (count : Nat) (steps : Nat → Nat) (chain : Nat)
    (sorted : arm_tweakable.SortedChains) : Prop where
  values_are : ∀ one, one < chain → cell sorted.values (placeOf count steps one) = values.val[one]?
  numbers_are : ∀ one, one < chain → (cell sorted.words_4 (placeOf count steps one)).map (·.val) = some (one * 2 ^ 16)
  indexes_are : ∀ one, one < chain →
    (cell sorted.first_index_words (placeOf count steps one)).map (·.val) = some (byteIn starts.val one * 2 ^ 16)
  places_are : ∀ one, one < chain → byteIn sorted.places.val one = placeOf count steps one
  indexes_low : ∀ place index, cell sorted.first_index_words place = some index → index.val ≤ 255 * 2 ^ 16

/-- What the loop that sorts the chains keeps: the values, their words, where each chain went, the next places, the number
of the next chain in its word, and this chain. -/
abbrev SortState := Array (Array Arm.Register 4#usize) 9#usize × Array (Array Std.U32 4#usize) 9#usize
  × Array (Array Std.U32 4#usize) 9#usize × Array Std.U8 35#usize × Array Std.U8 17#usize × Std.U32 × Std.Usize

theorem sorted_loop_spec (walking : Array Std.U8 17#usize) (values : Slice Arm.Register) (starts counts : Slice Std.U8)
    (few : values.length ≤ 35) (starts_enough : values.length ≤ starts.length) (counts_enough : values.length ≤ counts.length)
    (walking_are : ∀ least, least ≤ 16 → byteIn walking.val least = makingAtLeast values.length (stepsIn counts) least)
    (count : Std.Usize) (count_is : count.val = values.length) (table : Array (Array Arm.Register 4#usize) 9#usize)
    (numbers indexes : Array (Array Std.U32 4#usize) 9#usize) (places : Array Std.U8 35#usize)
    (indexes_low : ∀ place index, cell indexes place = some index → index.val ≤ 255 * 2 ^ 16) :
    arm_tweakable.SortedChains.new_loop values starts counts table numbers indexes places walking count 0#u32 0#usize
      ⦃ state => InOrder values starts values.length (stepsIn counts) values.length
        { values := state.1, words_4 := state.2.1, first_index_words := state.2.2.1, places := state.2.2.2 } ⦄ := by
  have values_length : values.val.length = values.length := rfl
  have starts_length : starts.val.length = starts.length := rfl
  have counts_length : counts.val.length = counts.length := rfl
  unfold arm_tweakable.SortedChains.new_loop
  apply loop.spec_decr_nat (fun (state : SortState) => count.val - state.2.2.2.2.2.2.val)
    (fun state => state.2.2.2.2.2.2.val ≤ count.val
      ∧ state.2.2.2.2.2.1.val = state.2.2.2.2.2.2.val * 2 ^ 16
      ∧ (∀ made, made < 16 → byteIn state.2.2.2.2.1.val (made + 1)
          = makingAtLeast values.length (stepsIn counts) (made + 1) + sameBefore (stepsIn counts) made state.2.2.2.2.2.2.val)
      ∧ InOrder values starts values.length (stepsIn counts) state.2.2.2.2.2.2.val
          { values := state.1, words_4 := state.2.1, first_index_words := state.2.2.1, places := state.2.2.2.1 })
  · rintro ⟨table, numbers, indexes, places, nextPlaces, chainWord, chain⟩ ⟨low, word_is, next_are, good⟩
    dsimp only at low word_is next_are good ⊢
    unfold arm_tweakable.SortedChains.new_loop.body
    by_cases inside : chain.val < count.val
    · have below : chain < count := by scalar_tac
      have chain_low : chain.val < values.length := by omega
      obtain ⟨step, step_is, step_value⟩ := byteIn_there counts.val chain.val (by omega)
      obtain ⟨first, first_is, first_value⟩ := byteIn_there starts.val chain.val (by omega)
      have value_is := List.getElem?_eq_getElem (l := values.val) (i := chain.val) (by omega)
      set value := values.val[chain.val]'(by omega)
      simp only [below, ↓reduceIte, slice_read _ _ _ step_is, slice_read _ _ _ first_is, slice_read _ _ _ value_is,
        lift, bind_ok]
      have steps_low := stepsIn_lt counts chain.val
      step as ⟨ made, made_is ⟩
      · rw [chain_length_is]; decide
      have made_value : made.val = stepsIn counts chain.val := by
        rw [made_is, chain_length_is, stepsIn, ← step_value]; simp
      step as ⟨ more, more_is ⟩
      obtain ⟨place, place_is, place_value⟩ := byteIn_there nextPlaces.val more.val (by simp; omega)
      have here : place.val = placeOf values.length (stepsIn counts) chain.val := by
        rw [place_value, more_is, next_are _ (by omega), made_value, placeOf]
      have place_low : placeOf values.length (stepsIn counts) chain.val < values.length := placeOf_lt chain_low
      simp only [array_read _ _ _ place_is, bind_ok]
      obtain ⟨group, lane, group_is, lane_is, group_value, lane_value⟩ :=
        group_and_lane (core.convert.num.FromUsizeU8.from place)
      rw [show (core.convert.num.FromUsizeU8.from place).val = place.val by simp] at group_value lane_value
      simp only [group_is, lane_is, bind_ok]
      obtain ⟨row, old, row_is, old_is, _⟩ := cell_there table place.val (by omega)
      obtain ⟨row4, old4, row4_is, old4_is, _⟩ := cell_there numbers place.val (by omega)
      obtain ⟨row5, old5, row5_is, old5_is, _⟩ := cell_there indexes place.val (by omega)
      have set_cell {item : Type} {table : Array (Array item 4#usize) 9#usize} {row : Array item 4#usize} (new : item)
          (row_is : table.val[place.val / 4]? = some row) (other : Nat) :
          cell (table.set group (row.set lane new)) other = if other = place.val then some new else cell table other :=
        cell_set table group lane row new place.val (by omega) group_value lane_value row_is other
      have set_value := set_cell value row_is
      have set_number := set_cell chainWord row4_is
      have set_index (word : Std.U32) := set_cell word row5_is
      have elsewhere (one : Nat) (before : one < chain.val) :
          placeOf values.length (stepsIn counts) one ≠ place.val := by
        rw [here]
        intro same
        have := placeOf_injective (by omega) chain_low same
        omega
      rw [← group_value] at row_is row4_is row5_is
      rw [← lane_value] at old_is old4_is old5_is
      obtain ⟨oldPlace, oldPlace_is, _⟩ := byteIn_there places.val chain.val (by simp; omega)
      simp only [array_read_mut _ _ _ row_is, array_read_mut _ _ _ row4_is, array_read_mut _ _ _ row5_is,
        array_write _ _ _ _ old_is, array_write _ _ _ _ old4_is, array_write _ _ _ _ old5_is, bind_ok,
        uncurry_apply_pair, array_write _ _ _ _ oldPlace_is]
      have first_low : (core.convert.num.FromU32U8.from first).val = first.val := by simp
      obtain ⟨firstWord, firstWord_is, firstWord_value⟩ := value_of_spec
        (raised_spec (core.convert.num.FromU32U8.from first) (by rw [first_low]; scalar_tac))
      rw [first_low, first_value] at firstWord_value
      simp only [firstWord_is, bind_ok]
      step as ⟨ after, after_is ⟩
      simp only [array_write _ _ _ _ place_is, bind_ok]
      obtain ⟨oneWord, oneWord_is, oneWord_value⟩ := value_of_spec (raised_spec 1#u32 (by decide))
      rw [show (1#u32).val = 1 from rfl, Nat.one_mul] at oneWord_value
      simp only [oneWord_is, bind_ok]
      step as ⟨ nextWord, nextWord_is ⟩
      obtain ⟨next, next_is, next_value⟩ := next_index chain count inside
      simp only [next_is, bind_ok, WP.spec_ok]
      refine ⟨by omega, by omega, fun other small => ?_, ⟨fun one before => ?_, fun one before => ?_, fun one before => ?_,
        fun one before => ?_, fun other index index_is => ?_⟩, by omega⟩
      · rw [Array.set_val_eq, byteIn_set _ _ _ _ (by simp; omega), next_value, sameBefore_next, more_is, next_are _ small]
        by_cases same : other = made.val
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), after_is, place_value, more_is, next_are _ (by omega), same]
          omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rfl
      · rw [set_value]
        by_cases last : one = chain.val
        · rw [last, ← here, ite_eq_left rfl, value_is]
        · rw [ite_eq_right (elsewhere one (by omega))]
          exact good.values_are one (by omega)
      · rw [set_number]
        by_cases last : one = chain.val
        · rw [last, ← here, ite_eq_left rfl, Option.map_some, word_is]
        · rw [ite_eq_right (elsewhere one (by omega))]
          exact good.numbers_are one (by omega)
      · rw [set_index]
        by_cases last : one = chain.val
        · rw [last, ← here, ite_eq_left rfl, Option.map_some, firstWord_value]
        · rw [ite_eq_right (elsewhere one (by omega))]
          exact good.indexes_are one (by omega)
      · rw [Array.set_val_eq, byteIn_set _ _ _ _ (by simp; omega)]
        by_cases last : one = chain.val
        · rw [ite_eq_left last, here, last]
        · rw [ite_eq_right last]
          exact good.places_are one (by omega)
      · rw [set_index] at index_is
        by_cases same : other = place.val
        · rw [ite_eq_left same] at index_is
          cases index_is
          have := first.hBounds
          rw [firstWord_value, ← first_value]
          scalar_tac
        · rw [ite_eq_right same] at index_is
          exact good.indexes_low other index index_is
    · have not_below : ¬ chain < count := by scalar_tac
      simp only [not_below, ↓reduceIte, WP.spec_ok]
      rwa [show chain.val = values.length by omega] at good
  · refine ⟨by simp, by simp, fun made small => ?_, ⟨?_, ?_, ?_, ?_, indexes_low⟩⟩
    · exact (walking_are _ (by omega)).trans (by rw [show sameBefore (stepsIn counts) made (0#usize).val = 0 from Nat.count_zero _]; rfl)
    all_goals
      intro one before
      exact absurd before (by simp)

/-- **The chains, sorted.** -/
theorem sorted_new_spec (walking : Array Std.U8 17#usize) (values : Slice Arm.Register) (starts counts : Slice Std.U8)
    (few : values.length ≤ 35) (starts_enough : values.length ≤ starts.length) (counts_enough : values.length ≤ counts.length)
    (walking_are : ∀ least, least ≤ 16 → byteIn walking.val least = makingAtLeast values.length (stepsIn counts) least) :
    arm_tweakable.SortedChains.new walking values starts counts ⦃ sorted =>
      InOrder values starts values.length (stepsIn counts) values.length sorted ⦄ := by
  have smallest : (core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len values) (Slice.len starts))
      (Slice.len counts)).val = values.length := by
    rw [least_of_two, least_of_two, Slice.len_val, Slice.len_val, Slice.len_val]; omega
  unfold arm_tweakable.SortedChains.new
  simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, lift, bind_ok]
  apply WP.spec_bind (sorted_loop_spec walking values starts counts few starts_enough counts_enough walking_are _ smallest
    _ _ _ _ fun place index index_is => by
      have inside : place < 36 := by
        by_contra past
        rw [cell, List.getElem?_eq_none (by simp; omega)] at index_is
        cases index_is
      rw [cell_repeated _ _ inside] at index_is
      cases index_is
      decide)
  rintro ⟨table, numbers, indexes, places⟩ good
  simpa only [uncurry_apply_pair, WP.spec_ok] using good

end ShrincsProofs.Rust.ArmSort
