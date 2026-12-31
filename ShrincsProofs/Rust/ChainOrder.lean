/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The order in which many chains walk together, longest first, apart from any code: which chains still walk at a
step are the first ones of the order, and their count is known before the walk. Then one chain, step after step.
-/
import ShrincsProofs.Spec.Stateful
import ShrincsProofs.Spec.Sha256Lemmas

namespace ShrincsProofs.Rust.ChainOrder

open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256

/-! ## The order -/

/-- The chains that make exactly `count` steps. -/
def chainsWith (chains : Nat) (steps : Nat → Nat) (count : Nat) : List Nat :=
  (List.range chains).filter fun chain => steps chain = count

/-- The chains that make `fewest` steps or more, longest first, ties in the order of the chains. -/
def longestFirst (chains : Nat) (steps : Nat → Nat) (fewest : Nat) : List Nat :=
  (List.range (16 - fewest)).flatMap fun fewer => chainsWith chains steps (15 - fewer)

/-- How many chains make more than `step` steps: those that still walk at this step. -/
def walkingCount (chains : Nat) (steps : Nat → Nat) (step : Nat) : Nat :=
  ((List.range chains).filter fun chain => step < steps chain).length

variable {chains : Nat} {steps : Nat → Nat}

theorem longestFirst_none : longestFirst chains steps 16 = [] := rfl

theorem longestFirst_next {fewest : Nat} (small : fewest ≤ 15) :
    longestFirst chains steps fewest
      = longestFirst chains steps (fewest + 1) ++ chainsWith chains steps fewest := by
  have last : 15 - (15 - fewest) = fewest := by omega
  unfold longestFirst
  rw [show 16 - fewest = (16 - (fewest + 1)) + 1 by omega, List.range_succ, List.flatMap_append]
  simp [last]

theorem mem_longestFirst {fewest chain : Nat} :
    chain ∈ longestFirst chains steps fewest ↔ chain < chains ∧ fewest ≤ steps chain ∧ steps chain ≤ 15 := by
  simp only [longestFirst, chainsWith, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨fewer, below, inside, same⟩
    omega
  · rintro ⟨inside, enough, few⟩
    exact ⟨15 - steps chain, by omega, inside, by omega⟩

/-- Those with `fewest` steps or more are those with more, and those with exactly as many. -/
theorem count_split (list : List Nat) (fewest : Nat) :
    (list.filter fun chain => fewest ≤ steps chain).length
      = (list.filter fun chain => fewest < steps chain).length
        + (list.filter fun chain => steps chain = fewest).length := by
  induction list with
  | nil => rfl
  | cons first others induction_hypothesis =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | (simp only [List.length_cons]; omega)

theorem longestFirst_length (few : ∀ chain, chain < chains → steps chain ≤ 15) (missing : Nat) (small : missing ≤ 16) :
    (longestFirst chains steps (16 - missing)).length
      = ((List.range chains).filter fun chain => 16 - missing ≤ steps chain).length := by
  induction missing with
  | zero =>
    have nobody : ((List.range chains).filter fun chain => 16 ≤ steps chain) = [] := by
      rw [List.filter_eq_nil_iff]
      intro chain inside
      have := few chain (List.mem_range.mp inside)
      simp only [decide_eq_true_eq]
      omega
    simp only [Nat.sub_zero, nobody, longestFirst_none]
  | succ missing induction_hypothesis =>
    have next : 16 - (missing + 1) + 1 = 16 - missing := by omega
    rw [longestFirst_next (by omega), next, List.length_append, induction_hypothesis (by omega),
      count_split _ (16 - (missing + 1)), chainsWith]
    congr 3
    funext chain
    simp only [decide_eq_decide]
    omega

/-- The chains that walk at `step` are those of the order that make more than `step` steps. -/
theorem walkingCount_is_a_length (few : ∀ chain, chain < chains → steps chain ≤ 15) {step : Nat} (small : step ≤ 15) :
    walkingCount chains steps step = (longestFirst chains steps (step + 1)).length := by
  have := longestFirst_length few (15 - step) (by omega)
  rw [show 16 - (15 - step) = step + 1 by omega] at this
  rw [this]
  rfl

/-- The order starts with those that make `count` steps or more. -/
theorem longestFirst_prefix (count : Nat) (small : count ≤ 16) :
    ∃ others, longestFirst chains steps 0 = longestFirst chains steps count ++ others ∧
      ∀ chain ∈ others, steps chain < count := by
  induction count with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ count induction_hypothesis =>
    obtain ⟨others, cut, shorter⟩ := induction_hypothesis (by omega)
    refine ⟨chainsWith chains steps count ++ others, ?_, ?_⟩
    · rw [cut, longestFirst_next (by omega), List.append_assoc]
    · intro chain member
      rcases List.mem_append.mp member with exactly | other
      · have : steps chain = count := by simpa [chainsWith] using (List.mem_filter.mp exactly).2
        omega
      · have := shorter chain other
        omega

/-- The first `walkingCount step` places hold the chains that walk at `step`, and no others. -/
theorem walks_iff (few : ∀ chain, chain < chains → steps chain ≤ 15) {step slot chain : Nat} (small : step ≤ 15)
    (there : (longestFirst chains steps 0)[slot]? = some chain) :
    slot < walkingCount chains steps step ↔ step < steps chain := by
  obtain ⟨others, cut, shorter⟩ := longestFirst_prefix (chains := chains) (steps := steps) (step + 1) (by omega)
  rw [walkingCount_is_a_length few small]
  rw [cut, List.getElem?_append] at there
  split at there
  · rename_i first
    have := (mem_longestFirst.mp (List.mem_of_getElem? there)).2.1
    exact ⟨fun _ => by omega, fun _ => first⟩
  · rename_i not_first
    have := shorter chain (List.mem_of_getElem? there)
    exact ⟨fun below => absurd below not_first, fun _ => by omega⟩

/-- Nobody is left out, and nobody comes from elsewhere. -/
theorem order_length (few : ∀ chain, chain < chains → steps chain ≤ 15) :
    (longestFirst chains steps 0).length = chains := by
  have := longestFirst_length few 16 (Nat.le_refl _)
  rw [Nat.sub_self] at this
  rw [this]
  simp

theorem walkingCount_le (step : Nat) : walkingCount chains steps step ≤ chains := by
  have := List.length_filter_le (fun chain => decide (step < steps chain)) (List.range chains)
  rwa [List.length_range] at this

theorem chainsWith_next (count chain : Nat) :
    chainsWith (chain + 1) steps count = chainsWith chain steps count ++ if steps chain = count then [chain] else [] := by
  unfold chainsWith
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

/-- While the order is built, there is room for the next chain. -/
theorem order_has_room (few : ∀ chain, chain < chains → steps chain ≤ 15) {count chain : Nat} (inside : chain < chains)
    (same : steps chain = count) :
    (longestFirst chains steps (count + 1) ++ chainsWith chain steps count).length < chains := by
  have small : count ≤ 15 := by
    have := few chain inside
    omega
  have more : (chainsWith (chain + 1) steps count).length ≤ (chainsWith chains steps count).length :=
    (List.Sublist.filter _ (List.range_sublist.mpr (by omega))).length_le
  rw [chainsWith_next, ite_eq_left same, List.length_append, List.length_singleton] at more
  have whole := longestFirst_length few (16 - count) (by omega)
  rw [show 16 - (16 - count) = count by omega, longestFirst_next small, List.length_append] at whole
  have fewer := List.length_filter_le (fun other => decide (count ≤ steps other)) (List.range chains)
  rw [List.length_range] at fewer
  rw [List.length_append]
  omega

/-! ## One chain -/

/-- The address of a step: that of the key, with the chain and the step in its last two words. -/
def stepAddress (keyAddress : List Nat) (chain step : Nat) : List Nat :=
  keyAddress.take 14 ++ bigEndian 4 chain ++ bigEndian 4 step

/-- The value a chain reaches from the index `start` after `count` steps. -/
def walked (pkSeed keyAddress : List Nat) (chain start : Nat) (value : List Nat) (count : Nat) : List Nat :=
  (List.range' start count).foldl
    (fun value step => tweakableHash pkSeed (stepAddress keyAddress chain step) value) value

theorem walked_next (pkSeed keyAddress : List Nat) (chain start : Nat) (value : List Nat) (count : Nat) :
    walked pkSeed keyAddress chain start value (count + 1)
      = tweakableHash pkSeed (stepAddress keyAddress chain (start + count))
          (walked pkSeed keyAddress chain start value count) := by
  rw [walked, List.range'_1_concat, List.foldl_concat]
  rfl

theorem sha256_length (message : List Nat) : (sha256 message).length = 32 := by
  simp [sha256, digestBytes, bigEndian_length]

theorem tweakableHash_length (pkSeed address input : List Nat) : (tweakableHash pkSeed address input).length = 16 := by
  rw [tweakableHash, List.length_take, sha256_length]
  rfl

theorem walked_length (pkSeed keyAddress : List Nat) (chain start : Nat) (value : List Nat) (count : Nat)
    (value_length : value.length = 16) : (walked pkSeed keyAddress chain start value count).length = 16 := by
  cases count with
  | zero => exact value_length
  | succ count => rw [walked_next, tweakableHash_length]

theorem stepAddress_of_wots_c (height index chain step : Nat) :
    stepAddress (wotsCHashAddress height index 0 0) chain step = wotsCHashAddress height index chain step := by
  have cut : wotsCHashAddress height index 0 0
      = (bigEndian 1 height ++ bigEndian 8 index ++ bigEndian 1 16 ++ bigEndian 4 0) ++ (bigEndian 4 0 ++ bigEndian 4 0) := by
    simp [wotsCHashAddress, packAddress]
  rw [stepAddress, cut, List.take_left' (by simp [bigEndian_length])]
  rfl

/-- The chain of the BIP, from `start` to `stop`. -/
theorem walked_is_wotsCChainIter (pkSeed value : List Nat) (height index chain start stop : Nat) :
    walked pkSeed (wotsCHashAddress height index 0 0) chain start value (stop - start)
      = wotsCChainIter value start stop pkSeed height index chain := by
  simp only [walked, stepAddress_of_wots_c, wotsCChainIter]

end ShrincsProofs.Rust.ChainOrder
