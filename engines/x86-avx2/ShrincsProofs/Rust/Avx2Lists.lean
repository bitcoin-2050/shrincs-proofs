/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the walk of eight chains reads in the lists of a key, what it writes back, and the steps it counts. Functions of
`src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Order
import ShrincsProofs.Rust.Avx2Blocks
import ShrincsProofs.Rust.Avx2Alone

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Rust.Loops ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Avx2Heads ShrincsProofs.Rust.Avx2Order
open ShrincsProofs.Rust.Avx2Walk ShrincsProofs.Rust.Avx2Values ShrincsProofs.Rust.Chains
  ShrincsProofs.Rust.TweakableHashes

namespace ShrincsProofs.Rust.Avx2Lists

open bitcoin2050_shrincs

/-- The lanes hold these numbers, all of them places of a list of `count`. -/
def Lanes (numbers : Array Std.Usize 8#usize) (chain : Nat → Nat) (count : Nat) : Prop :=
  ∀ lane, lane < 8 → chain lane < count ∧ ∃ number, numbers.val[lane]? = some number ∧ number.val = chain lane

theorem eight_chains_spec (sorted : Array Std.Usize 35#usize) (first count : Std.Usize) (order : List Nat)
    (chains : Nat)
    (holds : Holds sorted count order) (few : order.length ≤ 35) (inside : ∀ chain, chain ∈ order → chain < chains)
    (some_left : first.val < count.val) :
    avx2_tweakable.eight_chains sorted first count ⦃ numbers =>
      Lanes numbers (fun lane => order.getD (min (first.val + lane) (count.val - 1)) 0) chains ⦄ := by
  have count_is := holds.count_is
  obtain ⟨places, places_is, places_are⟩ :=
    value_of_spec (Avx2Blocks.eight_places_spec first count some_left (by scalar_tac))
  unfold avx2_tweakable.eight_chains avx2_tweakable.eight_chains_loop
  simp only [places_is, bind_ok]
  refine WP.spec_mono (filled_places _ 8 (Nat.le_refl _)
    (fun lane number => order.getD (min (first.val + lane) (count.val - 1)) 0 < chains
    ∧ number.val = order.getD (min (first.val + lane) (count.val - 1)) 0) _ ?_ ?_) ?_
  · intro now lane more
    have known := places_are lane.val more
    obtain ⟨place, place_there, place_value⟩ := Option.map_eq_some_iff.mp known
    have low : place.val < order.length := by omega
    have number_known := holds.places_are place.val low
    rw [List.getElem?_eq_getElem low] at number_known
    obtain ⟨number, number_there, number_value⟩ := Option.map_eq_some_iff.mp number_known
    have number_is : order.getD (min (first.val + lane.val) (count.val - 1)) 0 = number.val := by
      rw [← place_value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low, number_value]; rfl
    obtain ⟨old, old_there⟩ := there_is now lane.val (by simpa using more)
    refine ⟨number, ⟨?_, number_is.symm⟩, fun next next_is => ?_⟩
    · rw [number_is, number_value]; exact inside _ (List.getElem_mem low)
    · have below : lane < 8#usize := more
      simp only [avx2_tweakable.eight_chains_loop.body, lanes_are, below, ite_true,
        array_read places lane _ place_there,
        array_read sorted place _ number_there, array_write now lane _ number old_there, next_is, bind_ok]
  · intro now lane none
    have past : ¬ lane < 8#usize := none
    simp only [avx2_tweakable.eight_chains_loop.body, lanes_are, past, ite_false]
  · intro numbers are lane low
    obtain ⟨number, there, inside, value⟩ := are lane low
    exact ⟨inside, number, there, value⟩

theorem of_chains_spec (list : Slice Std.U8) (numbers : Array Std.Usize 8#usize) (chain : Nat → Nat)
    (lanes : Lanes numbers chain list.length) :
    avx2_tweakable.of_chains list numbers ⦃ found => ∀ lane,
      lane < 8 → laneOf found lane = byteAt list.val (chain lane) ⦄ := by
  unfold avx2_tweakable.of_chains avx2_tweakable.of_chains_loop
  refine WP.spec_mono (filled_places _ 8 (Nat.le_refl _) (fun lane found => found.val = byteAt list.val (chain lane)) _
    ?_ ?_) ?_
  · intro now lane more
    obtain ⟨inside, number, there, number_value⟩ := lanes lane.val more
    obtain ⟨byte, byte_there, byte_value⟩ := byteAt_there list.val (chain lane.val) inside
    rw [← number_value] at byte_there
    obtain ⟨old, old_there⟩ := there_is now lane.val (by simpa using more)
    refine ⟨core.convert.num.FromU32U8.from byte, by rw [← byte_value]; simp, fun next next_is => ?_⟩
    have below : lane < 8#usize := more
    simp only [avx2_tweakable.of_chains_loop.body, lanes_are, below, ite_true, array_read numbers lane _ there, lift,
      slice_read list number _ byte_there, array_write now lane _ _ old_there, next_is, bind_ok]
  · intro now lane none
    have past : ¬ lane < 8#usize := none
    simp only [avx2_tweakable.of_chains_loop.body, lanes_are, past, ite_false]
  · intro found are lane low
    obtain ⟨value, there, value_is⟩ := are lane low
    rw [laneOf, List.getD_eq_getElem?_getD, there]
    exact value_is

theorem load_from_spec (values : Slice Value) (numbers : Array Std.Usize 8#usize) (chain : Nat → Nat)
    (lanes : Lanes numbers chain values.length) :
    avx2_tweakable.load_from values numbers ⦃ loaded => ∀ lane,
      lane < 8 → valueAt loaded lane = valueOf values (chain lane) ⦄ := by
  have read (lane : Std.Usize) (low : lane.val < 8) : ∃ number value, Array.index_usize numbers lane = ok number ∧
      Slice.index_usize values number = ok value ∧ outputValues value = valueOf values (chain lane.val) := by
    obtain ⟨inside, number, there, number_value⟩ := lanes lane.val low
    have value_there := List.getElem?_eq_getElem (l := values.val) inside
    refine ⟨number, _, array_read _ _ _ there, slice_read _ _ _ (by rw [number_value]; exact value_there), ?_⟩
    rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, value_there]
    rfl
  obtain ⟨n0, v0, n0_is, v0_is, e0⟩ := read 0#usize (by decide)
  obtain ⟨n1, v1, n1_is, v1_is, e1⟩ := read 1#usize (by decide)
  obtain ⟨n2, v2, n2_is, v2_is, e2⟩ := read 2#usize (by decide)
  obtain ⟨n3, v3, n3_is, v3_is, e3⟩ := read 3#usize (by decide)
  obtain ⟨n4, v4, n4_is, v4_is, e4⟩ := read 4#usize (by decide)
  obtain ⟨n5, v5, n5_is, v5_is, e5⟩ := read 5#usize (by decide)
  obtain ⟨n6, v6, n6_is, v6_is, e6⟩ := read 6#usize (by decide)
  obtain ⟨n7, v7, n7_is, v7_is, e7⟩ := read 7#usize (by decide)
  unfold avx2_tweakable.load_from
  simp only [n0_is, n1_is, n2_is, n3_is, n4_is, n5_is, n6_is, n7_is, v0_is, v1_is, v2_is, v3_is, v4_is, v5_is, v6_is,
    v7_is,
    bind_ok]
  refine WP.spec_mono (load_values_spec _) fun loaded are lane low => ?_
  rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (are 0 low v0 rfl).trans e0
  · exact (are 1 low v1 rfl).trans e1
  · exact (are 2 low v2 rfl).trans e2
  · exact (are 3 low v3 rfl).trans e3
  · exact (are 4 low v4 rfl).trans e4
  · exact (are 5 low v5 rfl).trans e5
  · exact (are 6 low v6 rfl).trans e6
  · exact (are 7 low v7 rfl).trans e7

/-- The value of one chain, when it is there. -/
def endAt (values : List Value) (chain : Nat) : Option (List Nat) := (values[chain]?).map outputValues

theorem write_chains_spec (values : Slice Value) (numbers : Array Std.Usize 8#usize) (chain : Nat → Nat)
    (lanes : Lanes numbers chain values.length) (reached : Array Value 8#usize) (wanted : Nat → List Nat)
    (reached_are : ∀ lane, lane < 8 → (reached.val[lane]?).map outputValues = some (wanted (chain lane))) :
    avx2_tweakable.write_chains values numbers reached ⦃ after => after.length = values.length ∧
      (∀ other, endAt values.val other = some (wanted other) → endAt after.val other = some (wanted other)) ∧
      ∀ lane, lane < 8 → endAt after.val (chain lane) = some (wanted (chain lane)) ⦄ := by
  unfold avx2_tweakable.write_chains avx2_tweakable.write_chains_loop
  apply loop.spec_decr_nat (fun current => 8 - current.2.val) (fun current => current.2.val ≤ 8 ∧
    current.1.length = values.length ∧
    (∀ other, endAt values.val other = some (wanted other) → endAt current.1.val other = some (wanted other)) ∧
    ∀ lane, lane < current.2.val → endAt current.1.val (chain lane) = some (wanted (chain lane)))
  · rintro ⟨now, lane⟩ ⟨small, same_length, kept, written⟩
    dsimp only at small same_length kept written ⊢
    unfold avx2_tweakable.write_chains_loop.body
    rw [lanes_are]
    by_cases more : lane.val < 8
    · have below : lane < 8#usize := more
      obtain ⟨inside, number, there, number_value⟩ := lanes lane.val more
      obtain ⟨value, value_there, value_is⟩ := Option.map_eq_some_iff.mp (reached_are lane.val more)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = lane.val + 1 := next_value
      have now_inside : number.val < now.val.length := by
        have : now.val.length = now.length := rfl
        omega
      simp only [below, ite_true, array_read reached lane _ value_there, array_read numbers lane _ there,
        Chunks.slice_write now number _ value (List.getElem?_eq_getElem now_inside), next_is, bind_ok, WP.spec_ok]
      have here (other : Nat) : endAt (now.set number value).val other
          = if chain lane.val = other then some (wanted other) else endAt now.val other := by
        rw [endAt, Slice.set_val_eq, List.getElem?_set, number_value]
        by_cases same : chain lane.val = other
        · rw [ite_eq_left same, ite_eq_left (by omega), ite_eq_left same, ← same, ← value_is]; rfl
        · rw [ite_eq_right same, ite_eq_right same]; rfl
      refine ⟨⟨by omega, by simpa using same_length, fun other before => ?_, fun other low => ?_⟩, by omega⟩
      · rw [here]
        by_cases same : chain lane.val = other
        · rw [ite_eq_left same]
        · rw [ite_eq_right same]; exact kept other before
      · rw [here]
        by_cases same : chain lane.val = chain other
        · rw [ite_eq_left same]
        · rw [ite_eq_right same]
          exact written other (by have : other ≠ lane.val := fun equal => same (by rw [equal])
                                  omega)
    · have past : ¬ lane < 8#usize := more
      simp only [past, ite_false, WP.spec_ok]
      exact ⟨same_length, kept, fun other low => written other (by omega)⟩
  · exact ⟨Nat.zero_le _, rfl, fun _ same => same, fun lane below => absurd below (Nat.not_lt_zero _)⟩

theorem steps_to_the_ends_spec (indexes : Slice Std.U8) (few : indexes.length ≤ 35) :
    avx2_tweakable.steps_to_the_ends indexes ⦃ counts => ∀ chain, chain < indexes.length →
      ∃ count, counts.val[chain]? = some count ∧ count.val = 15 - byteAt indexes.val chain ⦄ := by
  have count_is : (core.cmp.impls.OrdUsize.min (Slice.len indexes) avx2_tweakable.MAX_CHAINS).val = indexes.length := by
    have most : avx2_tweakable.MAX_CHAINS.val = 35 := by simp [global_simps]
    have least : (core.cmp.impls.OrdUsize.min (Slice.len indexes) avx2_tweakable.MAX_CHAINS).val
      = min (Slice.len indexes).val avx2_tweakable.MAX_CHAINS.val := by simp
    rw [least, most, Slice.len_val]; omega
  have last : avx2_tweakable.LAST_INDEX = 15#u8 := by simp only [global_simps]
  unfold avx2_tweakable.steps_to_the_ends avx2_tweakable.steps_to_the_ends_loop
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdUsize.min (Slice.len indexes) avx2_tweakable.MAX_CHAINS = chain_count at count_is ⊢
  refine filled_places (length := 35#usize) _ indexes.length few
    (fun chain (count : Std.U8) => count.val = 15 - byteAt indexes.val chain) _ ?_ ?_
  · intro now chain more
    obtain ⟨index, there, index_value⟩ := byteAt_there indexes.val chain.val more
    obtain ⟨old, old_there⟩ := there_is now chain.val (Nat.lt_of_lt_of_le more few)
    have below : chain < chain_count := by rw [UScalar.lt_equiv, count_is]; exact more
    refine ⟨core.num.U8.saturating_sub 15#u8 index, ?_, fun next next_is => ?_⟩
    · rw [← index_value]
      simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val, Nat.max_eq_right (Nat.zero_le _)]
      exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (by have := (15#u8).bv.isLt; omega))
    · simp only [avx2_tweakable.steps_to_the_ends_loop.body, below, ite_true, slice_read indexes chain _ there, last,
        lift,
        array_write now chain _ _ old_there, next_is, bind_ok]
  · intro now chain none
    have past : ¬ chain < chain_count := by rw [UScalar.lt_equiv, count_is]; exact none
    simp only [avx2_tweakable.steps_to_the_ends_loop.body, past, ite_false]

theorem sum_of_steps_spec (counts : Slice Std.U8) (few : counts.length ≤ 35) :
    avx2_tweakable.sum_of_steps counts ⦃ total => total.val = ((List.range counts.length).map (byteAt counts.val)).sum ∧
      total.val ≤ 255 * 35 ⦄ := by
  unfold avx2_tweakable.sum_of_steps avx2_tweakable.sum_of_steps_loop
  apply loop.spec_decr_nat (fun current => counts.length - current.2.val)
    (fun current => current.2.val ≤ counts.length ∧
    current.1.val = ((List.range current.2.val).map (byteAt counts.val)).sum ∧ current.1.val ≤ 255 * current.2.val)
  · rintro ⟨total, chain⟩ ⟨small, total_is, bound⟩
    dsimp only at small total_is bound ⊢
    unfold avx2_tweakable.sum_of_steps_loop.body
    by_cases more : chain.val < counts.length
    · have below : chain < Slice.len counts := by rw [UScalar.lt_equiv, Slice.len_val]; exact more
      obtain ⟨count, there, count_value⟩ := byteAt_there counts.val chain.val more
      have byte : (core.convert.num.FromUsizeU8.from count).val = count.val := by simp
      have byte_small : count.val < 256 := count.bv.isLt
      obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := total)
        (y := core.convert.num.FromUsizeU8.from count) (by rw [byte]; scalar_tac))
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := chain) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = chain.val + 1 := next_value
      rw [byte] at sum_value
      simp only [below, ite_true, slice_read counts chain _ there, lift, sum_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, ?_, by omega⟩, by omega⟩
      rw [next_value, List.range_succ, List.map_append, List.sum_append, ← total_is, sum_value, count_value]
      simp
    · have past : ¬ chain < Slice.len counts := by rw [UScalar.lt_equiv, Slice.len_val]; exact more
      simp only [past, ite_false, WP.spec_ok]
      rw [show counts.length = chain.val by omega]
      exact ⟨total_is, by omega⟩
  · exact ⟨Nat.zero_le _, rfl, Nat.zero_le _⟩

end ShrincsProofs.Rust.Avx2Lists
