/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Where the Arm engine puts the chains of a key: those that make the most steps first, and in their own order when they
make as many. Numbers only: no instruction, and nothing of the crate.
-/
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.BigOperators.Fin

namespace ShrincsProofs.Rust.ArmOrder

variable (chains : Nat) (steps : Nat → Nat)

/-- How many chains make at least `least` steps. -/
def makingAtLeast (least : Nat) : Nat := Nat.count (fun chain => least ≤ steps chain) chains

/-- How many of the chains before this one make as many steps. -/
def sameBefore (count chain : Nat) : Nat := Nat.count (fun other => steps other = count) chain

/-- The place of a chain: after those that make more steps, and after those before it that make as many. -/
def placeOf (chain : Nat) : Nat := makingAtLeast chains steps (steps chain + 1) + sameBefore steps (steps chain) chain

variable {chains steps}

theorem makingAtLeast_split (least : Nat) :
    makingAtLeast chains steps least = makingAtLeast chains steps (least + 1) + sameBefore steps least chains := by
  induction chains with
  | zero => simp [makingAtLeast, sameBefore]
  | succ chains induction_hypothesis =>
    simp only [makingAtLeast, sameBefore, Nat.count_succ] at induction_hypothesis ⊢
    split_ifs <;> omega

theorem makingAtLeast_le (least : Nat) : makingAtLeast chains steps least ≤ chains := Nat.count_le _

theorem makingAtLeast_falls {few more : Nat} (ordered : few ≤ more) :
    makingAtLeast chains steps more ≤ makingAtLeast chains steps few :=
  Nat.count_mono_left (fun _ _ enough => le_trans ordered enough)

theorem makingAtLeast_none (least : Nat) (all_less : ∀ chain, chain < chains → steps chain < least) :
    makingAtLeast chains steps least = 0 := by
  rw [makingAtLeast, Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro chain inside
  have := all_less chain (Finset.mem_range.mp inside)
  omega

theorem sameBefore_lt {chain : Nat} (inside : chain < chains) :
    sameBefore steps (steps chain) chain < sameBefore steps (steps chain) chains :=
  Nat.count_strict_mono (p := fun other => steps other = steps chain) rfl inside

/-- **A chain is among the first `makingAtLeast least` ones if and only if it makes at least `least` steps.** -/
theorem placeOf_lt_iff {chain : Nat} (inside : chain < chains) (least : Nat) :
    placeOf chains steps chain < makingAtLeast chains steps least ↔ least ≤ steps chain := by
  have split := makingAtLeast_split (chains := chains) (steps := steps) (steps chain)
  have room := sameBefore_lt (steps := steps) inside
  constructor
  · intro before
    by_contra less
    have fall := makingAtLeast_falls (chains := chains) (steps := steps) (few := steps chain + 1) (more := least) (by omega)
    rw [placeOf] at before
    omega
  · intro enough
    have fall := makingAtLeast_falls (chains := chains) (steps := steps) enough
    rw [placeOf]
    omega

theorem placeOf_lt {chain : Nat} (inside : chain < chains) : placeOf chains steps chain < chains :=
  lt_of_lt_of_le ((placeOf_lt_iff inside 0).mpr (by omega)) (makingAtLeast_le 0)

/-- **Two chains never have the same place.** -/
theorem placeOf_injective {one other : Nat} (one_inside : one < chains) (other_inside : other < chains)
    (same : placeOf chains steps one = placeOf chains steps other) : one = other := by
  have one_least := (placeOf_lt_iff one_inside (steps other)).mp
    (same ▸ (placeOf_lt_iff other_inside (steps other)).mpr le_rfl)
  have other_least := (placeOf_lt_iff other_inside (steps one)).mp
    (same ▸ (placeOf_lt_iff one_inside (steps one)).mpr le_rfl)
  have same_steps : steps one = steps other := by omega
  rw [placeOf, placeOf, same_steps, Nat.add_left_cancel_iff] at same
  rcases Nat.lt_trichotomy one other with before | same_chain | after
  · have := Nat.count_strict_mono (p := fun chain => steps chain = steps other) same_steps before
    simp only [sameBefore] at same
    omega
  · exact same_chain
  · have := Nat.count_strict_mono (p := fun chain => steps chain = steps other) rfl after
    simp only [sameBefore] at same
    omega

theorem sameBefore_next (count chain : Nat) :
    sameBefore steps count (chain + 1) = sameBefore steps count chain + if steps chain = count then 1 else 0 :=
  Nat.count_succ _ _

/-- **The hashes of `limit` turns**: at each turn, one for each chain that still walks. -/
theorem sum_of_turns (limit : Nat) :
    ((List.range limit).map fun step => makingAtLeast chains steps (step + 1)).sum
      = ((List.range chains).map fun chain => min limit (steps chain)).sum := by
  induction limit with
  | zero => simp
  | succ limit induction_hypothesis =>
    rw [List.range_succ, List.map_append, List.sum_append, induction_hypothesis]
    clear induction_hypothesis
    induction chains with
    | zero => simp [makingAtLeast]
    | succ chains inner =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        makingAtLeast, Nat.count_succ] at inner ⊢
      split_ifs <;> omega

end ShrincsProofs.Rust.ArmOrder
