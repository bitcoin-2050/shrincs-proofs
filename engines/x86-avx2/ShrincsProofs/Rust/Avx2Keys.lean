/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key that a WOTS signature gives, on the AVX2 engine: the chains walk eight by eight, the longest first, then
the portable code compresses their ends. Functions of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Lists
import ShrincsProofs.Rust.EngineCounts

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Rust.Loops ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Avx2Heads ShrincsProofs.Rust.Avx2Order
open ShrincsProofs.Rust.Avx2Walk ShrincsProofs.Rust.Avx2Values ShrincsProofs.Rust.Chains
  ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.Avx2Lists ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.WholeKeys
  ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.EngineCounts

namespace ShrincsProofs.Rust.Avx2Keys

open bitcoin2050_shrincs

theorem ends_in_order (values : List Value) (chains : Nat) (length : values.length = chains) (wanted : Nat → List Nat)
    (are : ∀ chain, chain < chains → endAt values chain = some (wanted chain)) :
    (values.flatMap fun value => byteValues value.val) = (List.range chains).flatMap wanted := by
  have same : values.map outputValues = (List.range chains).map wanted := by
    apply List.ext_getElem?
    intro chain
    rw [List.getElem?_map, List.getElem?_map]
    by_cases inside : chain < chains
    · rw [List.getElem?_range inside]; exact are chain inside
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  rw [List.flatMap_def, List.flatMap_def, ← same]
  rfl

/-- The ends of the chains whose turn has come, eight at a time. -/
theorem key_loop_spec (start : HashWords) (from_ : avx2_hashes.Start)
    (start_is : ∀ place, place < 8 → Avx2Rounds.stateAt from_.state place = start) (chainsAddress : address.Address)
    (plain : (addressValues chainsAddress).drop 14 = List.replicate 8 0) (indexes counts : Slice Std.U8)
    (values : Slice Value) (chains : Nat) (few : chains ≤ 35) (values_length : values.length = chains)
    (indexes_length : indexes.length = chains) (counts_length : counts.length = chains)
    (low : ∀ chain, chain < chains → byteAt indexes.val chain ≤ 15)
    (counts_are : ∀ chain, chain < chains → byteAt counts.val chain = 15 - byteAt indexes.val chain)
    (sorted : Array Std.Usize 35#usize) (count : Std.Usize)
    (holds : Holds sorted count (longestFirst chains (byteAt counts.val) 0)) (ends : Array Value 35#usize) :
    avx2_tweakable.KeyFromSignature.run_loop chainsAddress indexes values from_ counts ends sorted count 0#usize
      ⦃ after =>
      ∀ chain, chain < chains → endAt after.val chain = some (walkedFrom start (addressValues chainsAddress) chain
        (byteAt indexes.val chain) (valueOf values chain) (15 - byteAt indexes.val chain)) ⦄ := by
  have counts_low (chain : Nat) (inside : chain < chains) : byteAt counts.val chain ≤ 15 := by
    rw [counts_are chain inside]; omega
  have order_length := order_length counts_low
  have count_is := holds.count_is
  have from_order (chain : Nat) (there : chain ∈ longestFirst chains (byteAt counts.val) 0) : chain < chains :=
    (mem_longestFirst.mp there).1
  generalize order_is : longestFirst chains (byteAt counts.val) 0 = order at holds order_length count_is from_order
  let wanted (chain : Nat) := walkedFrom start (addressValues chainsAddress) chain (byteAt indexes.val chain)
    (valueOf values chain) (15 - byteAt indexes.val chain)
  unfold avx2_tweakable.KeyFromSignature.run_loop
  apply loop.spec_decr_nat (fun current => 48 - current.2.val) (fun current => current.2.val < 48 ∧
    ∀ place, place < current.2.val → ∀ chain, order[place]? = some chain → endAt current.1.val chain = some
      (wanted chain))
  · rintro ⟨now, first⟩ ⟨bound, written⟩
    dsimp only at bound written ⊢
    unfold avx2_tweakable.KeyFromSignature.run_loop.body
    by_cases more : first.val < count.val
    · have below : first < count := more
      obtain ⟨numbers, numbers_are, lanes⟩ := value_of_spec (eight_chains_spec sorted first count order chains holds
        (by omega) from_order more)
      let chain (lane : Nat) := order.getD (min (first.val + lane) (count.val - 1)) 0
      change Lanes numbers chain chains at lanes
      have chain_small (lane : Nat) : chain lane < 2 ^ 16 := by
        have there : min (first.val + lane) (count.val - 1) < order.length := by omega
        have := from_order (chain lane) (by
          simp only [chain, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem there, Option.getD_some]
          exact List.getElem_mem there)
        omega
      obtain ⟨heads, group, heads_are, group_is, ready, addresses⟩ :=
        chains_ready_spec start from_ start_is chainsAddress
        plain numbers chain chain_small fun lane inside => (lanes lane inside).2
      obtain ⟨starts, starts_is, starts_are⟩ := value_of_spec (of_chains_spec indexes numbers chain
        (by rw [indexes_length]; exact lanes))
      obtain ⟨steps, steps_is, steps_are⟩ := value_of_spec (of_chains_spec counts numbers chain
        (by rw [counts_length]; exact lanes))
      obtain ⟨loaded, loaded_is, loaded_are⟩ := value_of_spec (load_from_spec values numbers chain
        (by rw [values_length]; exact lanes))
      obtain ⟨reached, reached_is, reached_are⟩ :=
        value_of_spec (walk_spec { starts := starts, step_counts := steps } group
        start _ (fun lane => headWords_length _) ready (addressValues chainsAddress) chain addresses
          (fun lane inside => by
          dsimp only
          have := (lanes lane inside).1
          rw [starts_are lane inside, steps_are lane inside, counts_are _ this]
          have := low _ this
          omega) loaded)
      obtain ⟨stored, stored_is, stored_are⟩ := value_of_spec (store_values_spec reached)
      have ends_length : (Array.to_slice now).length = 35 := by simp
      obtain ⟨after, after_is, same_length, kept, now_written⟩ :=
        value_of_spec (write_chains_spec (Array.to_slice now) numbers
        chain (fun lane inside => ⟨by have := (lanes lane inside).1; omega, (lanes lane inside).2⟩) stored wanted
        fun lane inside => by
          rw [stored_are lane inside, reached_are lane inside, loaded_are lane inside]
          dsimp only
          rw [starts_are lane inside, steps_are lane inside, counts_are _ (lanes lane inside).1])
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := 8#usize) (by scalar_tac))
      have next_value : next.val = first.val + 8 := next_value
      have back : (Array.from_slice now after).val = after.val := by
        rw [Array.from_slice_val]
        exact same_length.trans ends_length
      simp only [below, ite_true, numbers_are, heads_are, group_is, starts_is, steps_is, loaded_is, reached_is, lift,
        Array.to_slice_mut, stored_is, after_is, lanes_are, next_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
      refine ⟨⟨by omega, fun place inside one there => ?_⟩, by omega⟩
      rw [back]
      by_cases earlier : place < first.val
      · refine kept one ?_
        have := written place earlier one there
        simpa [Array.to_slice] using this
      · have place_low : place < order.length := (List.getElem?_eq_some_iff.mp there).1
        have this_lane := now_written (place - first.val) (by omega)
        have same : chain (place - first.val) = one := by
          simp only [chain]
          rw [show min (first.val + (place - first.val)) (count.val - 1) = place by
            omega, List.getD_eq_getElem?_getD, there]
          rfl
        rwa [same] at this_lane
    · have past : ¬ first < count := more
      simp only [past, ite_false, WP.spec_ok]
      intro chain inside
      have there : chain ∈ order := by
        rw [← order_is]
        exact mem_longestFirst.mpr ⟨inside, Nat.zero_le _, counts_low chain inside⟩
      obtain ⟨place, place_low, place_is⟩ := List.mem_iff_getElem.mp there
      exact written place (by omega) chain (by rw [List.getElem?_eq_getElem place_low, place_is])
  · exact ⟨by change (0 : Nat) < 48; decide, fun place below => absurd below (Nat.not_lt_zero _)⟩

theorem key_run_spec (asked : whole_constructions.KeyFromSignature) (from_ : avx2_hashes.Start)
    (state : Array Std.U32 8#usize)
    (start_is : ∀ place, place < 8 → Avx2Rounds.stateAt from_.state place = hashWordsOf state) (chains : Nat)
    (few : chains ≤ 35) (values_length : asked.values.length = chains) (indexes_length : asked.indexes.length = chains)
    (low : ∀ chain, chain < chains → byteAt asked.indexes.val chain ≤ 15)
    (plain : (addressValues asked.chains).drop 14 = List.replicate 8 0) :
    avx2_tweakable.KeyFromSignature.run asked from_ state ⦃ result =>
      result.1.val = ((List.range chains).map fun chain => 15 - byteAt asked.indexes.val chain).sum
        + (22 + 16 * chains + 9 + 63) / 64 ∧
      ∃ output, result.2 = { asked with output } ∧ byteValues output.val
        = keyOfSignature (hashWordsOf state) (addressValues asked.chains) (addressValues asked.public_key) chains
          (byteAt asked.indexes.val) (valueOf asked.values) ⦄ := by
  have count_is : (core.cmp.impls.OrdUsize.min
    (core.cmp.impls.OrdUsize.min (Slice.len asked.values) (Slice.len asked.indexes))
      avx2_tweakable.MAX_CHAINS).val = chains := by
    have most : avx2_tweakable.MAX_CHAINS.val = 35 := by simp [global_simps]
    have least (one other : Std.Usize) : (core.cmp.impls.OrdUsize.min one other).val = min one.val other.val := by simp
    rw [least, least, most, Slice.len_val, Slice.len_val, values_length, indexes_length]; omega
  obtain ⟨all_counts, all_counts_are, each_count⟩ := value_of_spec (steps_to_the_ends_spec asked.indexes (by omega))
  unfold avx2_tweakable.KeyFromSignature.run
  simp only [lift, bind_ok, all_counts_are]
  generalize core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len asked.values)
    (Slice.len asked.indexes))
    avx2_tweakable.MAX_CHAINS = chain_count at count_is ⊢
  obtain ⟨counts, counts_is, counts_length, counts_same⟩ := value_of_spec (first_elements all_counts chain_count
    (by change _ ≤ 35; omega))
  rw [count_is] at counts_length counts_same
  have counts_are (chain : Nat) (inside : chain < chains) : byteAt counts.val chain
    = 15 - byteAt asked.indexes.val chain := by
    obtain ⟨count, there, count_value⟩ := each_count chain (by omega)
    obtain ⟨other, other_there, other_value⟩ :=
      byteAt_there counts.val chain (by rw [← counts_length] at inside; exact inside)
    rw [counts_same chain inside, there] at other_there
    rw [← other_value, ← count_value, Option.some.inj other_there]
  obtain ⟨⟨sorted, count⟩, sorted_is, holds⟩ := value_of_spec (longest_walks_first_spec counts chains counts_length few
    fun chain inside => by rw [counts_are chain inside]; omega)
  obtain ⟨ends, ends_is, ends_are⟩ := value_of_spec (key_loop_spec (hashWordsOf state) from_ start_is asked.chains plain
    asked.indexes counts asked.values chains few values_length indexes_length counts_length low counts_are sorted count
      holds
    (Array.repeat 35#usize (Array.repeat 16#usize 0#u8)))
  obtain ⟨given, given_is, given_length, given_same⟩ := value_of_spec (first_elements ends chain_count
    (by change _ ≤ 35; omega))
  rw [count_is] at given_length given_same
  obtain ⟨output, output_is, output_bytes⟩ :=
    value_of_spec (Avx2Alone.compress_values_alone_spec state asked.public_key given
    (by omega))
  obtain ⟨total, total_is, total_value, total_small⟩ := value_of_spec (sum_of_steps_spec counts (by omega))
  obtain ⟨blocks, blocks_is, blocks_value⟩ := value_of_spec (Avx2Alone.blocks_of_values_spec chain_count (by omega))
  obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := total) (y := blocks) (by scalar_tac))
  simp only [counts_is, sorted_is, ends_is, given_is, output_is, total_is, blocks_is, sum_is, bind_ok,
    uncurry_apply_pair,
    WP.spec_ok]
  refine ⟨?_, output, rfl, ?_⟩
  · rw [sum_value, total_value, blocks_value, count_is, counts_length]
    congr 2
    exact List.map_congr_left fun chain there => counts_are chain (List.mem_range.mp there)
  · rw [output_bytes, keyOfSignature, ends_in_order given.val chains given_length _ fun chain inside => ?_]
    rw [endAt, given_same chain inside]
    exact ends_are chain inside

/-- What the program gives back when a construction is asked: nothing done on the engines that leave it, and on AVX2
what `run` gives, with its compressions counted. -/
theorem constructs_gives (hashes : tweakable.TweakableHash) (asked built : whole_constructions.Construction)
    (compressions : Std.Usize)
    (run_is : avx2_tweakable.run hashes.seeded_state (whole_work.Work.Construction asked)
      = ok (compressions, whole_work.Work.Construction built)) :
    whole_constructions.TweakableHash.constructs hashes asked = ok (false, hashes, asked) ∨
    ∃ after, whole_constructions.TweakableHash.constructs hashes asked = ok (true, after, built) ∧
      after.seeded_state = hashes.seeded_state ∧ Counted hashes.hashing after.hashing compressions.val := by
  obtain ⟨⟨engine, count⟩, state⟩ := hashes
  obtain ⟨kind⟩ := engine
  unfold whole_constructions.TweakableHash.constructs tweakable.TweakableHash.does_whole engine.HashEngine.does_whole
  cases kind with
  | Portable =>
    left
    simp only [bind_ok, uncurry_apply_pair]
  | Instructions instructions =>
    cases instructions with
    | ShaNi lanes =>
      left
      simp only [instruction_lanes.sha_or_avx2.X86Lanes.run_whole, sha256_x86_lanes.X86ShaNiLanes.run_whole, bind_ok,
        uncurry_apply_pair]
    | Avx2 lanes =>
      right
      dsimp only at run_is
      simp only [instruction_lanes.sha_or_avx2.X86Lanes.run_whole, avx2_lanes.Avx2Lanes.run_whole, run_is, bind_ok,
        uncurry_apply_pair, engine.HashEngine.count, lift]
      refine ⟨_, rfl, rfl, ?_⟩
      exact count_counted (by simp only [engine.HashEngine.count, lift, bind_ok])

theorem whole_key_gives (hashes : tweakable.TweakableHash) (chainsAddress keyAddress : address.Address)
    (indexes : Slice Std.U8) (values : Slice (Array Std.U8 16#usize)) (chains : Nat) (few : chains ≤ 35)
    (values_length : values.length = chains) (indexes_length : indexes.length = chains)
    (low : ∀ chain, chain < chains → byteAt indexes.val chain ≤ 15)
    (plain : (addressValues chainsAddress).drop 14 = List.replicate 8 0) :
    whole_constructions.TweakableHash.whole_key_from_signature hashes (Array.make 2#usize [chainsAddress, keyAddress])
      indexes values = ok (none, hashes) ∨
    ∃ key after, whole_constructions.TweakableHash.whole_key_from_signature hashes
        (Array.make 2#usize [chainsAddress, keyAddress]) indexes values = ok (some key, after) ∧
      after.seeded_state = hashes.seeded_state ∧
      Counted hashes.hashing after.hashing (((List.range chains).map fun chain => 15 - byteAt indexes.val chain).sum
        + (22 + 16 * chains + 9 + 63) / 64) ∧
      byteValues key.val = keyOfSignature (hashWordsOf hashes.seeded_state) (addressValues chainsAddress)
        (addressValues keyAddress) chains (byteAt indexes.val) (valueOf values) := by
  obtain ⟨start, start_is, start_hash⟩ := value_of_spec (Avx2Rounds.load_spec hashes.seeded_state)
  let asked : whole_constructions.KeyFromSignature :=
    { chains := chainsAddress, public_key := keyAddress, indexes, values, output := Array.repeat 16#usize 0#u8 }
  obtain ⟨⟨compressions, built⟩, run_is, count_is, key, built_is, key_is⟩ := value_of_spec
    (key_run_spec asked start _ start_hash chains few values_length indexes_length low plain)
  dsimp only at built_is count_is key_is
  subst built_is
  have given := constructs_gives hashes (whole_constructions.Construction.KeyFromSignature asked)
    (whole_constructions.Construction.KeyFromSignature { asked with output := key }) compressions (by
      unfold avx2_tweakable.run
      simp only [start_is, bind_ok, run_is, uncurry_apply_pair, avx2_vectors.clear_registers,
        core.core_arch.x86.avx._mm256_zeroall])
  have chains_there : Array.index_usize (Array.make 2#usize [chainsAddress, keyAddress]) 0#usize = ok chainsAddress :=
    array_read _ _ _ rfl
  have key_there : Array.index_usize (Array.make 2#usize [chainsAddress, keyAddress]) 1#usize = ok keyAddress :=
    array_read _ _ _ rfl
  unfold whole_constructions.TweakableHash.whole_key_from_signature
  simp only [chains_there, key_there, bind_ok]
  rcases given with nothing | ⟨after, done, same_state, counted⟩
  · left
    simp only [asked] at nothing
    simp only [nothing, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
    rfl
  · right
    rw [count_is] at counted
    refine ⟨key, after, ?_, same_state, counted, key_is⟩
    simp only [asked] at done
    simp only [done, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
    rfl

end ShrincsProofs.Rust.Avx2Keys
