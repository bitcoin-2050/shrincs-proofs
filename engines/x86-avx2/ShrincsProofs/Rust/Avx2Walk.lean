/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Eight chains that walk side by side, each from its own index and for its own number of steps: a chain that has made its
own steps keeps its value while the others go on. Functions of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Hashes
import ShrincsProofs.Rust.WholeKeys

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Values
  ShrincsProofs.Rust.Avx2Hashes
open ShrincsProofs.Rust.Tails ShrincsProofs.Rust.WholeKeys ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.Copies

namespace ShrincsProofs.Rust.Avx2Walk

open bitcoin2050_shrincs

/-- What a list says of one lane. -/
def laneOf (numbers : Array Std.U32 8#usize) (place : Nat) : Nat := (numbers.val.getD place 0#u32).val

theorem lanes_are : avx2_vectors.LANES = 8#usize := by simp only [global_simps]

theorem raised_spec (value : Std.U32) (small : value.val < 2 ^ 16) :
    ∃ raised : Std.U32, value <<< avx2_tweakable.HIGH_HALF = ok raised ∧ raised.val = value.val * 2 ^ 16 := by
  refine ⟨⟨value.bv <<< (16 : Nat)⟩, by simp only [avx2_tweakable.HIGH_HALF]; rfl, ?_⟩
  change (value.bv <<< (16 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by change value.val * 2 ^ 16 < 2 ^ 32; omega)

theorem greatest_spec (counts : Array Std.U32 8#usize) :
    avx2_tweakable.greatest counts ⦃ most =>
      (∀ place, place < 8 → laneOf counts place ≤ most.val) ∧ ∃ place, place < 8 ∧ most.val = laneOf counts place ⦄ :=
        by
  unfold avx2_tweakable.greatest avx2_tweakable.greatest_loop
  apply loop.spec_decr_nat (fun current => 8 - current.2.val)
    (fun current => current.2.val ≤ 8 ∧ (∀ place, place < current.2.val → laneOf counts place ≤ current.1.val) ∧
      (current.1.val = 0 ∨ ∃ place, place < 8 ∧ current.1.val = laneOf counts place))
  · rintro ⟨most, lane⟩ ⟨small, least, one_is⟩
    dsimp only at small least one_is ⊢
    unfold avx2_tweakable.greatest_loop.body
    rw [lanes_are]
    by_cases more : lane.val < 8
    · have below : lane < 8#usize := more
      obtain ⟨count, there⟩ : ∃ count, counts.val[lane.val]? = some count :=
        ⟨_, List.getElem?_eq_getElem (by simpa using more)⟩
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = lane.val + 1 := next_value
      simp only [below, ite_true, array_read counts lane _ there, next_is, bind_ok, lift, WP.spec_ok]
      have greater : (core.cmp.impls.OrdU32.max most count).val = max most.val count.val := by simp
      have here : laneOf counts lane.val = count.val := by
        rw [laneOf, List.getD_eq_getElem?_getD, there]; rfl
      refine ⟨⟨by omega, fun place inside => ?_, ?_⟩, by omega⟩
      · rw [greater]
        by_cases same : place = lane.val
        · rw [same, here]
          exact Nat.le_max_right _ _
        · exact Nat.le_trans (least place (by omega)) (Nat.le_max_left _ _)
      · rw [greater, ← here]
        by_cases larger : laneOf counts lane.val ≤ most.val
        · rw [Nat.max_eq_left larger]; exact one_is
        · rw [Nat.max_eq_right (by omega)]; exact Or.inr ⟨lane.val, more, rfl⟩
    · have past : ¬ lane < 8#usize := more
      simp only [past, ite_false, WP.spec_ok]
      refine ⟨fun place inside => least place (by omega), ?_⟩
      rcases one_is with none | one
      · have first := least 0 (by omega)
        exact ⟨0, by decide, by omega⟩
      · exact one
  · exact ⟨Nat.zero_le _, fun place inside => absurd inside (Nat.not_lt_zero _), Or.inl rfl⟩

theorem signed_less (first second : Word) (first_small : first.toNat < 2 ^ 31) (second_small : second.toNat < 2 ^ 31) :
    first.slt second = decide (first.toNat < second.toNat) := by
  have first_is : first.toInt = first.toNat := by rw [BitVec.toInt_eq_toNat_cond]; exact ite_eq_left (by omega)
  have second_is : second.toInt = second.toNat := by rw [BitVec.toInt_eq_toNat_cond]; exact ite_eq_left (by omega)
  simp only [BitVec.slt, first_is, second_is, Int.ofNat_lt]

theorem raised_index (index : Nat) (small : index < 2 ^ 16) : (highHalf (BitVec.ofNat 32 (index * 2 ^ 16))).toNat
    = index := by
  rw [highHalf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- What the lanes hold after `step` steps of the longest walk. -/
structure AfterSteps (start : HashWords) (keyAddress : List Nat) (chain first count : Nat → Nat)
  (values : Nat → List Nat)
    (step : Nat) (reached : Array Avx2.Register 4#usize) (index : Avx2.Register) : Prop where
  values_are : ∀ place, place < 8 → valueAt reached place
    = walkedFrom start keyAddress (chain place) (first place) (values place) (min step (count place))
  index_is : Each index fun place => BitVec.ofNat 32 ((first place + step) * 2 ^ 16)

theorem walk_spec (self : avx2_tweakable.Walk) (group : avx2_hashes.Group) (start : HashWords) (heads : Nat → List Word)
    (five : ∀ place, (heads place).length = 5) (ready : ReadyFor start heads group) (keyAddress : List Nat)
    (chain : Nat → Nat) (address_is : ∀ place, place < 8 → ∀ step, step < 2 ^ 16 →
      stepAddress keyAddress (chain place) step = wordBytes (heads place) ++ bigEndian 2 step)
    (low : ∀ place, place < 8 → laneOf self.starts place + laneOf self.step_counts place < 2 ^ 16)
    (values : Array Avx2.Register 4#usize) :
    avx2_tweakable.Walk.run self group values ⦃ reached => ∀ place, place < 8 → valueAt reached place
      = walkedFrom start keyAddress (chain place) (laneOf self.starts place) (valueAt values place)
          (laneOf self.step_counts place) ⦄ := by
  obtain ⟨most, most_is, most_greatest, longest, longest_inside, most_one⟩ :=
    value_of_spec (greatest_spec self.step_counts)
  obtain ⟨counts, counts_is, counts_each⟩ := value_of_spec (load_words_each self.step_counts)
  obtain ⟨starts, starts_is, starts_each⟩ := value_of_spec (load_words_each self.starts)
  obtain ⟨index, index_is, index_each⟩ := value_of_spec (low_halves_raised_each starts)
  have counts_value (place : Nat) (small : place < 8) : (Avx2.dword counts place).toNat
    = laneOf self.step_counts place := by
    rw [counts_each place small]; rfl
  have starts_value (place : Nat) (small : place < 8) : (Avx2.dword starts place).toNat = laneOf self.starts place := by
    rw [starts_each place small]; rfl
  unfold avx2_tweakable.Walk.run
  simp only [most_is, counts_is, starts_is, index_is, bind_ok]
  unfold avx2_tweakable.Walk.run_loop
  apply loop.spec_decr_nat (fun current => most.val - current.2.2.val)
    (fun current => current.2.2.val ≤ most.val ∧ AfterSteps start keyAddress chain (laneOf self.starts)
      (laneOf self.step_counts) (valueAt values) current.2.2.val current.1 current.2.1)
  · rintro ⟨reached, index, step⟩ ⟨small, after⟩
    dsimp only at small after ⊢
    unfold avx2_tweakable.Walk.run_loop.body
    by_cases more : step.val < most.val
    · have below : step < most := more
      obtain ⟨hashed, hashed_is, hashed_at⟩ := value_of_spec (hash_of_one start heads five group ready index reached
        (fun place => wordBytes (heads place) ++ halfWordBytes (highHalf (Avx2.dword index place))) fun _ _ => rfl)
      obtain ⟨steps, steps_is, steps_each⟩ := value_of_spec (repeated_each step)
      obtain ⟨mask, mask_is, mask_each⟩ := value_of_spec (is_greater_each counts steps)
      obtain ⟨chosen, chosen_is, chosen_at⟩ := value_of_spec (selected_each mask hashed reached _ mask_each)
      obtain ⟨raised, raised_is, raised_value⟩ := raised_spec 1#u32 (by decide)
      obtain ⟨one, one_is, one_each⟩ := value_of_spec (repeated_each raised)
      obtain ⟨index_next, index_next_is, index_next_each⟩ := value_of_spec (sum_each index one)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (U32.add_spec (x := step) (y := 1#u32) (by scalar_tac))
      have next_value : next.val = step.val + 1 := next_value
      simp only [below, ite_true, hashed_is, steps_is, mask_is, chosen_is, raised_is, one_is, index_next_is, next_is,
        bind_ok,
        WP.spec_ok]
      refine ⟨⟨by omega, fun place inside => ?_, fun place inside => ?_⟩, by omega⟩
      · have bound := low place inside
        have step_is : (Avx2.dword steps place).toNat = step.val := by rw [steps_each place inside]; rfl
        rw [valueAt, chosen_at place inside, next_value]
        by_cases walks : step.val < laneOf self.step_counts place
        · have is_chosen : (Avx2.dword steps place).slt (Avx2.dword counts place) = true := by
            rw [signed_less _ _ (by omega) (by rw [counts_value place inside]; omega), step_is,
              counts_value place inside]
            exact decide_eq_true walks
          rw [is_chosen, ite_eq_left rfl]
          refine (hashed_at place inside).trans ?_
          rw [after.values_are place inside, after.index_is place inside, halfWordBytes, raised_index _ (by omega),
            ← address_is place inside _ (by omega), Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
              walkedFrom_next]
        · have not_chosen : (Avx2.dword steps place).slt (Avx2.dword counts place) = false := by
            by_cases large : step.val < 2 ^ 31
            · rw [signed_less _ _ (by omega) (by rw [counts_value place inside]; omega), step_is,
                counts_value place inside]
              exact decide_eq_false walks
            · exfalso
              exact large (Nat.lt_of_lt_of_le more (by have := low longest longest_inside; omega))
          rw [not_chosen]
          refine (after.values_are place inside).trans ?_
          rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      · rw [index_next_each place inside]
        dsimp only
        rw [after.index_is place inside, one_each place inside, next_value]
        apply BitVec.eq_of_toNat_eq
        have : raised.bv.toNat = 2 ^ 16 := raised_value
        rw [BitVec.toNat_add, this, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    · have past : ¬ step < most := more
      simp only [past, ite_false, WP.spec_ok]
      intro place inside
      have enough := most_greatest place inside
      rw [after.values_are place inside, Nat.min_eq_right (by omega)]
  · refine ⟨Nat.zero_le _, fun place inside => ?_, fun place inside => ?_⟩
    · have zero : (0#u32).val = 0 := rfl
      dsimp only
      rw [zero, Nat.zero_min]; rfl
    · have bound := low place inside
      rw [index_each place inside]
      apply BitVec.eq_of_toNat_eq
      have zero : (0#u32).val = 0 := rfl
      rw [BitVec.toNat_shiftLeft, starts_value place inside, BitVec.toNat_ofNat, Nat.shiftLeft_eq, zero, Nat.add_zero]

end ShrincsProofs.Rust.Avx2Walk
