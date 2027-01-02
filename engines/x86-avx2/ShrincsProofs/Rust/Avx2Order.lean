/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The chains of a key, those that make the most steps first: the program builds the order of `ChainOrder.lean`. Functions
of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Heads

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Loops ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Avx2Heads

namespace ShrincsProofs.Rust.Avx2Order

open bitcoin2050_shrincs

/-- One byte of a list, as a number. -/
def byteAt (bytes : List Std.U8) (place : Nat) : Nat := (byteValues bytes).getD place 0

theorem byteAt_there (bytes : List Std.U8) (place : Nat) (inside : place < bytes.length) :
    ∃ value, bytes[place]? = some value ∧ value.val = byteAt bytes place := by
  refine ⟨_, List.getElem?_eq_getElem inside, ?_⟩
  simp [byteAt, byteValues, List.getD_eq_getElem?_getD, inside]

/-- The first `count` places hold the chains of the list. -/
structure Holds (sorted : Array Std.Usize 35#usize) (count : Std.Usize) (chains : List Nat) : Prop where
  count_is : count.val = chains.length
  places_are : ∀ place, place < chains.length → (sorted.val[place]?).map (fun chain : Std.Usize => chain.val)
    = chains[place]?

theorem holds_one_more {sorted : Array Std.Usize 35#usize} {count : Std.Usize} {chains : List Nat}
    (holds : Holds sorted count chains) (room : chains.length < 35) (chain next : Std.Usize)
      (next_is : next.val = count.val + 1) :
    Holds (sorted.set count chain) next (chains ++ [chain.val]) := by
  have length : sorted.val.length = 35 := by simp
  refine ⟨by rw [next_is, holds.count_is, List.length_append, List.length_singleton], fun place inside => ?_⟩
  rw [List.length_append, List.length_singleton] at inside
  rw [Array.set_val_eq, List.getElem?_set, holds.count_is]
  by_cases last : chains.length = place
  · rw [ite_eq_left last, ite_eq_left (by omega), ← last]
    simp
  · rw [ite_eq_right last, List.getElem?_append_left (by omega)]
    exact holds.places_are place (by omega)

theorem chains_with_spec (counts : Slice Std.U8) (chains : Nat) (chains_is : counts.length = chains) (few : chains ≤ 35)
    (low : ∀ chain, chain < chains → byteAt counts.val chain ≤ 15) (sorted : Array Std.Usize 35#usize)
    (sorted_count chain_count : Std.Usize) (chain_count_is : chain_count.val = chains) (more_steps : Std.U8)
    (holds : Holds sorted sorted_count (longestFirst chains (byteAt counts.val) (more_steps.val + 1)))
    (small : more_steps.val ≤ 15) :
    avx2_tweakable.longest_walks_first_loop0_loop0 counts sorted sorted_count chain_count more_steps 0#usize ⦃ after =>
      Holds after.1 after.2 (longestFirst chains (byteAt counts.val) more_steps.val) ⦄ := by
  unfold avx2_tweakable.longest_walks_first_loop0_loop0
  apply loop.spec_decr_nat (fun current => chains - current.2.2.val) (fun current => current.2.2.val ≤ chains ∧
    Holds current.1 current.2.1 (longestFirst chains (byteAt counts.val) (more_steps.val + 1)
      ++ chainsWith current.2.2.val (byteAt counts.val) more_steps.val))
  · rintro ⟨sorted, count, chain⟩ ⟨inside, holds⟩
    dsimp only at inside holds ⊢
    unfold avx2_tweakable.longest_walks_first_loop0_loop0.body
    by_cases more : chain.val < chains
    · have below : chain < chain_count := by rw [UScalar.lt_equiv, chain_count_is]; exact more
      obtain ⟨steps, there, steps_value⟩ := byteAt_there counts.val chain.val (by rw [← chains_is] at more; exact more)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := chain) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = chain.val + 1 := next_value
      by_cases same : steps = more_steps
      · have same_value : byteAt counts.val chain.val = more_steps.val := by rw [← steps_value, same]
        have room := order_has_room low more same_value
        obtain ⟨old, old_there⟩ := there_is sorted count.val (by rw [holds.count_is]; exact Nat.lt_of_lt_of_le room few)
        obtain ⟨count_next, count_next_is, count_next_value⟩ :=
          value_of_spec (Usize.add_spec (x := count) (y := 1#usize)
          (by have := holds.count_is; scalar_tac))
        simp only [below, ite_true, slice_read counts chain _ there, same, array_write sorted count _ chain old_there,
          count_next_is, next_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next_value, chainsWith_next, ite_eq_left same_value, ← List.append_assoc]
        exact holds_one_more holds (Nat.lt_of_lt_of_le room few) chain count_next count_next_value
      · have other_value : ¬ byteAt counts.val chain.val = more_steps.val := by
          rw [← steps_value]; exact fun equal => same (UScalar.eq_of_val_eq equal)
        simp only [below, ite_true, slice_read counts chain _ there, same, ite_false, next_is, bind_ok,
          uncurry_apply_pair,
          WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next_value, chainsWith_next, ite_eq_right other_value, List.append_nil]
        exact holds
    · have past : ¬ chain < chain_count := by rw [UScalar.lt_equiv, chain_count_is]; exact more
      simp only [past, ite_false, WP.spec_ok]
      rw [longestFirst_next small]
      rwa [show chain.val = chains by omega] at holds
  · refine ⟨Nat.zero_le _, ?_⟩
    have none : chainsWith 0 (byteAt counts.val) more_steps.val = [] := rfl
    change Holds sorted sorted_count (_ ++ chainsWith 0 _ _)
    rw [none, List.append_nil]
    exact holds

theorem longest_walks_first_spec (counts : Slice Std.U8) (chains : Nat) (chains_is : counts.length = chains)
    (few : chains ≤ 35)
    (low : ∀ chain, chain < chains → byteAt counts.val chain ≤ 15) :
    avx2_tweakable.longest_walks_first counts ⦃ sorted =>
      Holds sorted.1 sorted.2 (longestFirst chains (byteAt counts.val) 0) ⦄ := by
  have most : avx2_tweakable.MAX_CHAINS.val = 35 := by simp [global_simps]
  have chain_count_is : (core.cmp.impls.OrdUsize.min (Slice.len counts) avx2_tweakable.MAX_CHAINS).val = chains := by
    have : (Slice.len counts).val = chains := by rw [Slice.len_val, ← chains_is]
    have least : (core.cmp.impls.OrdUsize.min (Slice.len counts) avx2_tweakable.MAX_CHAINS).val
      = min (Slice.len counts).val avx2_tweakable.MAX_CHAINS.val := by simp
    omega
  obtain ⟨first, first_is, first_value⟩ : ∃ first : Std.U8, avx2_tweakable.LAST_INDEX + 1#u8 = ok first ∧ first.val
    = 16 := by
    have last : avx2_tweakable.LAST_INDEX = 15#u8 := by simp only [global_simps]
    rw [last]
    exact value_of_spec (U8.add_spec (x := 15#u8) (y := 1#u8) (by scalar_tac))
  unfold avx2_tweakable.longest_walks_first
  simp only [lift, bind_ok, first_is]
  generalize core.cmp.impls.OrdUsize.min (Slice.len counts) avx2_tweakable.MAX_CHAINS = chain_count at chain_count_is ⊢
  unfold avx2_tweakable.longest_walks_first_loop0
  apply loop.spec_decr_nat (fun current => current.2.2.val) (fun current => current.2.2.val ≤ 16 ∧
    Holds current.1 current.2.1 (longestFirst chains (byteAt counts.val) current.2.2.val))
  · rintro ⟨sorted, count, more_steps⟩ ⟨small, holds⟩
    dsimp only at small holds ⊢
    unfold avx2_tweakable.longest_walks_first_loop0.body
    by_cases more : 0 < more_steps.val
    · have some_left : more_steps > 0#u8 := more
      obtain ⟨fewer, fewer_is, fewer_value⟩ := value_of_spec (U8.sub_spec (x := more_steps) (y := 1#u8) (by scalar_tac))
      have fewer_value : fewer.val + 1 = more_steps.val := by
        have one : (1#u8).val = 1 := rfl
        omega
      rw [← fewer_value] at holds
      obtain ⟨⟨after, after_count⟩, after_is, after_holds⟩ := value_of_spec
        (chains_with_spec counts chains chains_is few low sorted count chain_count chain_count_is fewer holds (by
          omega))
      simp only [some_left, ite_true, fewer_is, after_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨⟨by omega, after_holds⟩, by omega⟩
    · have none_left : ¬ more_steps > 0#u8 := more
      simp only [none_left, ite_false, WP.spec_ok]
      rwa [show more_steps.val = 0 by omega] at holds
  · refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [first_value, longestFirst_none]
    exact ⟨rfl, fun place inside => absurd inside (Nat.not_lt_zero _)⟩

end ShrincsProofs.Rust.Avx2Order
