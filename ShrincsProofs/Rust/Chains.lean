/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The chains of the crate (`src/chains.rs`), as Aeneas translated them: all chains of a key walk together, longest
first, and each one reaches the value that `wots_c_chain_iter` of the BIP gives.
-/
import ShrincsProofs.Rust.ChainOrder
import ShrincsProofs.Rust.TweakableHashes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.ChainOrder

namespace ShrincsProofs.Rust.Chains

open bitcoin2050_shrincs

theorem max_steps : chains.MAX_STEPS = ok 15#usize := by
  unfold chains.MAX_STEPS
  congr 1
  apply UScalar.eq_of_val_eq
  simp [params.WOTS_TW_CHAIN_LAST_INDEX]

/-- `at_most` gives the smaller of the two. -/
theorem at_most_spec (count limit : Std.Usize) :
    chains.at_most count limit ⦃ result => result.val = min count.val limit.val ⦄ := by
  unfold chains.at_most
  split
  · rename_i above
    have : limit.val < count.val := above
    simp only [WP.spec_ok]
    omega
  · rename_i not_above
    have : ¬ limit.val < count.val := not_above
    simp only [WP.spec_ok]
    omega

/-! ## Reading a walk -/

/-- The start index of a chain, and the steps it makes. -/
def startOf (walk : chains.ChainWalk) (chain : Nat) : Nat := (byteValues walk.start_indexes.val).getD chain 0
def stepsOf (stepCounts : Slice Std.U8) (chain : Nat) : Nat := (byteValues stepCounts.val).getD chain 0

/-- The value of a chain. -/
def valueOf (values : Slice (Array Std.U8 16#usize)) (chain : Nat) : List Nat :=
  (values.val.map outputValues).getD chain []

/-- A byte read from a slice. -/
theorem byte_read (bytes : Slice Std.U8) (place : Std.Usize) (inside : place.val < bytes.length) :
    ∃ value, Slice.index_usize bytes place = ok value ∧ value.val = (byteValues bytes.val).getD place.val 0 := by
  obtain ⟨value, value_is, read⟩ := value_of_spec (Slice.index_usize_spec bytes place inside)
  refine ⟨value, value_is, ?_⟩
  have inside_list : place.val < bytes.val.length := inside
  rw [read, byteValues, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside_list]
  simp

/-! ## How many chains walk at each step -/

/-- One count. -/
def countAt (counts : Array Std.Usize 15#usize) (step : Nat) : Nat := (counts.val.map (·.val)).getD step 0

theorem count_read (counts : Array Std.Usize 15#usize) (step : Std.Usize) (inside : step.val < 15) :
    ∃ value, Array.index_usize counts step = ok value ∧ value.val = countAt counts step.val := by
  obtain ⟨value, value_is, read⟩ := value_of_spec (Array.index_usize_spec counts step (by simpa using inside))
  refine ⟨value, value_is, ?_⟩
  have inside_list : step.val < counts.val.length := by simpa using inside
  rw [read, countAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside_list]
  simp

theorem count_written (counts : Array Std.Usize 15#usize) (step : Std.Usize) (value : Std.Usize) (other : Nat)
    (inside : step.val < 15) :
    countAt (counts.set step value) other = if step.val = other then value.val else countAt counts other := by
  have inside_list : step.val < counts.val.length := by simpa using inside
  simp only [countAt, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set, inside_list,
    ↓reduceIte]
  split <;> simp

/-- One chain counted: one more at each step it makes. -/
theorem one_chain_counted_spec (counts : Array Std.Usize 15#usize) (chainSteps : Std.Usize) (few : chainSteps.val ≤ 15)
    (room : ∀ step, countAt counts step < 2 ^ 31) :
    chains.chains_walking_at_each_step_loop0_loop0 counts chainSteps 0#usize ⦃ result =>
      ∀ step, countAt result step = countAt counts step + if step < chainSteps.val then 1 else 0 ⦄ := by
  unfold chains.chains_walking_at_each_step_loop0_loop0
  apply loop.spec_decr_nat (fun current => chainSteps.val - current.2.val)
    (fun current => current.2.val ≤ chainSteps.val ∧
      ∀ step, countAt current.1 step = countAt counts step + if step < current.2.val then 1 else 0)
  · rintro ⟨current, step⟩ ⟨step_low, counted⟩
    unfold chains.chains_walking_at_each_step_loop0_loop0.body
    dsimp only at step_low counted ⊢
    split
    · rename_i below
      have step_below : step.val < chainSteps.val := below
      obtain ⟨value, value_is, value_read⟩ := count_read current step (by omega)
      have value_small : value.val < 2 ^ 31 := by
        rw [value_read, counted, ite_eq_right (by omega)]
        exact room step.val
      simp only [value_is, bind_ok]
      step as ⟨ more, more_is ⟩
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Array.update_spec current step more
        (by simpa using (by omega : step.val < 15)))
      simp only [updated_is, bind_ok]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, fun other => ?_, by omega⟩
      rw [updated_value, count_written _ _ _ _ (by omega), counted other]
      split
      · rename_i same
        rw [more_is, value_read, counted, ← same, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rename_i different
        congr 1
        split <;> split <;> omega
    · rename_i not_below
      have : ¬ step.val < chainSteps.val := not_below
      simp only [WP.spec_ok]
      intro other
      rw [counted other, show step.val = chainSteps.val by omega]
  · exact ⟨by simp, fun step => by simp⟩

theorem walkingCount_next (steps : Nat → Nat) (chain step : Nat) :
    walkingCount (chain + 1) steps step = walkingCount chain steps step + if step < steps chain then 1 else 0 := by
  unfold walkingCount
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split <;> rfl

/-- **The counts are those of the order**: at each step, how many chains have it to make. -/
theorem walking_counts_spec (stepCounts : Slice Std.U8) (few_chains : stepCounts.length ≤ 256)
    (few : ∀ chain, chain < stepCounts.length → stepsOf stepCounts chain ≤ 15) :
    chains.chains_walking_at_each_step stepCounts ⦃ result =>
      ∀ step, countAt result step = walkingCount stepCounts.length (stepsOf stepCounts) step ⦄ := by
  unfold chains.chains_walking_at_each_step chains.chains_walking_at_each_step_loop0
  apply loop.spec_decr_nat (fun current => stepCounts.length - current.2.val)
    (fun current => current.2.val ≤ stepCounts.length ∧
      ∀ step, countAt current.1 step = walkingCount current.2.val (stepsOf stepCounts) step)
  · rintro ⟨current, chain⟩ ⟨chain_low, counted⟩
    unfold chains.chains_walking_at_each_step_loop0.body
    dsimp only at chain_low counted ⊢
    split
    · rename_i below
      have inside : chain.val < stepCounts.length := by scalar_tac
      obtain ⟨steps, steps_is, steps_read⟩ := byte_read stepCounts chain inside
      have steps_few : steps.val ≤ 15 := by rw [steps_read]; exact few _ inside
      simp only [steps_is, bind_ok, lift, max_steps]
      apply WP.spec_bind (at_most_spec _ _)
      intro counting counting_is
      have counting_value : counting.val = steps.val := by
        rw [counting_is]
        simp
        omega
      apply WP.spec_bind (one_chain_counted_spec current counting (by omega) (fun step => by
        rw [counted]
        have := walkingCount_le (chains := chain.val) (steps := stepsOf stepCounts) step
        omega))
      intro updated updated_is
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, fun step => ?_, by omega⟩
      rw [updated_is, counted, next_is, walkingCount_next]
      rw [counting_value, steps_read]
      rfl
    · rename_i not_below
      have all : chain.val = stepCounts.length := by scalar_tac
      simp only [WP.spec_ok]
      intro step
      rw [counted, all]
  · refine ⟨by simp, fun step => ?_⟩
    simp only [countAt, Array.repeat_val, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp [walkingCount]

/-! ## The chains of one key, in walking order -/

/-- What a walk over the chains of one key is given. -/
def OneKey (walk : chains.ChainWalk) (key : address.Address) (chainCount : Nat) : Prop :=
  walk.key_addresses.val = [key] ∧ chainCount ≤ walk.chains_per_key.val ∧
    walk.start_indexes.length = chainCount ∧ walk.step_counts.length = chainCount ∧ chainCount ≤ 256 ∧
    ∀ chain, chain < chainCount → startOf walk chain + stepsOf walk.step_counts chain ≤ 15

section
variable {walk : chains.ChainWalk} {key : address.Address} {chainCount : Nat} (one_key : OneKey walk key chainCount)
include one_key

theorem OneKey.key_address : walk.key_addresses.val = [key] := one_key.1
theorem OneKey.in_one_key : chainCount ≤ walk.chains_per_key.val := one_key.2.1
theorem OneKey.start_count : walk.start_indexes.length = chainCount := one_key.2.2.1
theorem OneKey.step_count : walk.step_counts.length = chainCount := one_key.2.2.2.1
theorem OneKey.few_chains : chainCount ≤ 256 := one_key.2.2.2.2.1
theorem OneKey.within : ∀ chain, chain < chainCount → startOf walk chain + stepsOf walk.step_counts chain ≤ 15 := one_key.2.2.2.2.2

end

/-- The block of a chain after `count` steps: the address of the next step, and the value reached. -/
def blockOf (pkSeed keyAddress : List Nat) (starts : Nat → Nat) (valuesAt : Nat → List Nat) (chain count : Nat) :
    List Nat :=
  paddedTail (stepAddress keyAddress chain (starts chain + count)
    ++ walked pkSeed keyAddress chain (starts chain) (valuesAt chain) count)

/-- The chains are at the places `order` says, each with its block after the steps it has made. -/
structure InOrder (pkSeed keyAddress : List Nat) (starts : Nat → Nat) (valuesAt : Nat → List Nat)
    {CAPACITY : Std.Usize} (sorted : chains.SortedChains CAPACITY) (order : List Nat) (made : Nat → Nat) : Prop where
  count : sorted.count.val = order.length
  fits : order.length ≤ CAPACITY.val
  position : ∀ slot chain : Nat, order[slot]? = some chain → (sorted.positions.val[slot]?).map (fun byte : Std.U8 => byte.val) = some chain
  start : ∀ slot chain : Nat, order[slot]? = some chain → (sorted.start_indexes.val[slot]?).map (fun byte : Std.U8 => byte.val) = some (starts chain)
  block : ∀ slot chain : Nat, order[slot]? = some chain → (sorted.blocks.val[slot]?).map (fun block : Array Std.U8 64#usize => byteValues block.val)
    = some (blockOf pkSeed keyAddress starts valuesAt chain (made chain))

theorem stepAddress_length (keyAddress : List Nat) (chain step : Nat) (key_length : keyAddress.length = 22) :
    (stepAddress keyAddress chain step).length = 22 := by
  simp [stepAddress, bigEndian_length, key_length]

/-- The address of a chain of the key. -/
theorem chain_address_spec (walk : chains.ChainWalk) (key : address.Address) (chainCount : Nat)
    (one_key : OneKey walk key chainCount) (position : Std.Usize) (inside : position.val < chainCount) :
    chains.chain_address walk position ⦃ result =>
      addressValues result = (addressValues key).take 14 ++ bigEndian 4 position.val ++ (addressValues key).drop 18 ⦄ := by
  have in_one_key := one_key.in_one_key
  have few_chains := one_key.few_chains
  unfold chains.chain_address
  have some_chain : ¬ walk.chains_per_key = 0#usize := fun none => by
    have : walk.chains_per_key.val = 0 := by rw [none]; rfl
    omega
  rw [ite_eq_right some_chain]
  step as ⟨ keyNumber, keyNumber_is ⟩
  step as ⟨ chainInKey, chainInKey_is ⟩
  have first_key : keyNumber.val = 0 := by rw [keyNumber_is]; exact Nat.div_eq_of_lt (by omega)
  have same_chain : chainInKey.val = position.val := by rw [chainInKey_is]; exact Nat.mod_eq_of_lt (by omega)
  have addressed : ¬ keyNumber ≥ Slice.len walk.key_addresses := fun past => by
    have : (Slice.len walk.key_addresses).val ≤ keyNumber.val := past
    have : (Slice.len walk.key_addresses).val = 1 := by simp [one_key.key_address]
    omega
  rw [ite_eq_right addressed]
  obtain ⟨address, address_is, address_read⟩ := value_of_spec (Slice.index_usize_spec walk.key_addresses keyNumber
    (by have : walk.key_addresses.length = 1 := by simp [Slice.length, one_key.key_address]
        omega))
  have address_value : address = key := by
    rw [address_read]
    simp [one_key.key_address, first_key]
  simp only [address_is, bind_ok, lift]
  apply WP.spec_mono (with_chain_index_spec address _)
  intro result result_is
  have index_value : (UScalar.cast .U32 chainInKey).val = position.val := by
    rw [UScalar.cast_val_eq, same_chain]
    exact Nat.mod_eq_of_lt (show position.val < 2 ^ 32 by omega)
  rw [result_is, address_value, index_value]

/-- What a chain appended to the order adds to a list of the same length. -/
theorem appended_read {α β : Type} (list : List α) (order : List Nat) (new : α) (read : α → β) (promise : Nat → β)
    (chain : Nat) (new_is : read new = promise chain) (room : order.length < list.length)
    (before : ∀ slot other : Nat, order[slot]? = some other → (list[slot]?).map read = some (promise other)) :
    ∀ slot other : Nat, (order ++ [chain])[slot]? = some other
      → ((list.set order.length new)[slot]?).map read = some (promise other) := by
  intro slot other there
  rw [List.getElem?_append] at there
  rw [List.getElem?_set]
  split at there
  · rename_i first
    rw [ite_eq_right (by omega)]
    exact before slot other there
  · rename_i not_first
    have last : slot = order.length := by
      by_contra other_place
      rw [List.getElem?_eq_none (by simp; omega)] at there
      cases there
    subst last
    rw [ite_eq_left rfl, ite_eq_left room, Option.map_some, new_is]
    simp at there
    rw [there]

/-- One chain put after the others, with its first block. -/
theorem append_spec {CAPACITY : Std.Usize} (sorted : chains.SortedChains CAPACITY) (walk : chains.ChainWalk)
    (key : address.Address) (chainCount : Nat) (one_key : OneKey walk key chainCount) (pkSeed : List Nat)
    (valuesAt : Nat → List Nat) (order : List Nat)
    (in_order : InOrder pkSeed (addressValues key) (startOf walk) valuesAt sorted order fun _ => 0)
    (room : order.length < CAPACITY.val) (position : Std.Usize) (inside : position.val < chainCount)
    (value : Array Std.U8 16#usize) (value_is : valuesAt position.val = byteValues value.val) :
    chains.SortedChains.append sorted walk position value ⦃ result =>
      InOrder pkSeed (addressValues key) (startOf walk) valuesAt result (order ++ [position.val]) fun _ => 0 ⦄ := by
  have few_chains := one_key.few_chains
  have key_length := addressValues_length key
  have start_low : startOf walk position.val ≤ 15 := by
    have := one_key.within position.val inside
    omega
  obtain ⟨startIndex, startIndex_is, startIndex_read⟩ := byte_read walk.start_indexes position
    (by rw [one_key.start_count]; exact inside)
  change startIndex.val = startOf walk position.val at startIndex_read
  have a_place : ¬ sorted.count ≥ CAPACITY := fun full => by
    have : CAPACITY.val ≤ sorted.count.val := full
    have := in_order.count
    omega
  unfold chains.SortedChains.append
  rw [ite_eq_right a_place]
  simp only [startIndex_is, bind_ok]
  apply WP.spec_bind (chain_address_spec walk key chainCount one_key position inside)
  intro address address_is
  apply WP.spec_bind (f_block_spec address value)
  intro block block_is
  simp only [lift, bind_ok]
  apply WP.spec_bind (set_chain_step_spec block _ value _ _ block_is (addressValues_length address)
    (byteValues_array_length value))
  intro first_block first_block_is
  have first_block_value : byteValues first_block.val
      = blockOf pkSeed (addressValues key) (startOf walk) valuesAt position.val 0 := by
    have front : (addressValues address).take 18 = (addressValues key).take 14 ++ bigEndian 4 position.val := by
      rw [address_is, List.take_left' (by simp [bigEndian_length, key_length])]
    have start_value : (core.convert.num.FromU32U8.from startIndex).val = startOf walk position.val := by
      simpa using startIndex_read
    rw [first_block_is, front, start_value, blockOf, walked]
    simp [stepAddress, value_is]
  have count_is := in_order.count
  obtain ⟨blocks, blocks_is, blocks_value⟩ := value_of_spec (Array.update_spec sorted.blocks sorted.count first_block
    (by simpa using (by omega : sorted.count.val < CAPACITY.val)))
  obtain ⟨starts, starts_is, starts_value⟩ := value_of_spec (Array.update_spec sorted.start_indexes sorted.count startIndex
    (by simpa using (by omega : sorted.count.val < CAPACITY.val)))
  obtain ⟨positions, positions_is, positions_value⟩ := value_of_spec (Array.update_spec sorted.positions sorted.count
    (UScalar.cast .U8 position) (by simpa using (by omega : sorted.count.val < CAPACITY.val)))
  simp only [blocks_is, starts_is, positions_is, bind_ok]
  step as ⟨ next, next_is ⟩
  have position_value : (UScalar.cast .U8 position).val = position.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (show position.val < 256 by omega)
  exact {
    count := by simp only [next_is, List.length_append, List.length_singleton]; omega
    fits := by simp only [List.length_append, List.length_singleton]; omega
    position := by
      simp only [positions_value, Array.set_val_eq, count_is]
      exact appended_read _ order _ (fun byte : Std.U8 => byte.val) (fun chain => chain) _ position_value (by simpa using room)
        in_order.position
    start := by
      simp only [starts_value, Array.set_val_eq, count_is]
      exact appended_read _ order _ (fun byte : Std.U8 => byte.val) (startOf walk) _ startIndex_read (by simpa using room)
        in_order.start
    block := by
      simp only [blocks_value, Array.set_val_eq, count_is]
      exact appended_read _ order _ (fun block : Array Std.U8 64#usize => byteValues block.val)
        (fun chain => blockOf pkSeed (addressValues key) (startOf walk) valuesAt chain 0) _ first_block_value
        (by simpa using room) in_order.block }

/-! ## The sort -/

theorem value_read (values : Slice (Array Std.U8 16#usize)) (place : Std.Usize) (inside : place.val < values.length) :
    ∃ value, Slice.index_usize values place = ok value ∧ valueOf values place.val = byteValues value.val := by
  obtain ⟨value, value_is, read⟩ := value_of_spec (Slice.index_usize_spec values place inside)
  refine ⟨value, value_is, ?_⟩
  have inside_list : place.val < values.val.length := inside
  rw [read, valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside_list]
  simp [outputValues]

variable {CAPACITY : Std.Usize} (walk : chains.ChainWalk) (key : address.Address) (chainCount : Nat)
  (one_key : OneKey walk key chainCount) (pkSeed : List Nat) (values : Slice (Array Std.U8 16#usize))
  (value_count : values.length = chainCount) (capacity : chainCount ≤ CAPACITY.val)

include one_key value_count capacity

omit capacity in
theorem chain_count_spec : chains.chain_count walk values ⦃ result => result.val = chainCount ⦄ := by
  have start_count := one_key.start_count
  have step_count := one_key.step_count
  unfold chains.chain_count
  apply WP.spec_bind (at_most_spec _ _)
  intro started started_is
  apply WP.spec_mono (at_most_spec _ _)
  intro result result_is
  simp only [Slice.len_val] at started_is result_is
  omega

/-- The chains with one number of steps, put after those that make more. -/
theorem same_steps_spec (chainTotal : Std.Usize) (total_is : chainTotal.val = chainCount) (sorted : chains.SortedChains CAPACITY) (stepCount : Std.Usize) (small : stepCount.val ≤ 15)
    (in_order : InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) sorted
      (longestFirst chainCount (stepsOf walk.step_counts) (stepCount.val + 1)) fun _ => 0) :
    chains.sort_longest_walks_first_loop0_loop0 walk.key_addresses walk.chains_per_key walk.start_indexes
      walk.step_counts walk.secrecy values sorted chainTotal stepCount 0#usize ⦃ result =>
        InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) result
          (longestFirst chainCount (stepsOf walk.step_counts) stepCount.val) fun _ => 0 ⦄ := by
  have few_chains := one_key.few_chains
  have few : ∀ chain, chain < chainCount → stepsOf walk.step_counts chain ≤ 15 := fun chain inside => by
    have := one_key.within chain inside
    omega
  unfold chains.sort_longest_walks_first_loop0_loop0
  apply loop.spec_decr_nat (fun current => chainCount - current.2.val)
    (fun current => current.2.val ≤ chainCount ∧
      InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) current.1
        (longestFirst chainCount (stepsOf walk.step_counts) (stepCount.val + 1)
          ++ chainsWith current.2.val (stepsOf walk.step_counts) stepCount.val) fun _ => 0)
  · rintro ⟨current, position⟩ ⟨position_low, current_order⟩
    unfold chains.sort_longest_walks_first_loop0_loop0.body
    dsimp only at position_low current_order ⊢
    split
    · rename_i below
      have inside : position.val < chainCount := by
        have : position.val < chainTotal.val := below
        omega
      obtain ⟨steps, steps_is, steps_read⟩ := byte_read walk.step_counts position
        (by rw [one_key.step_count]; exact inside)
      change steps.val = stepsOf walk.step_counts position.val at steps_read
      simp only [steps_is, bind_ok, lift]
      have steps_value : (core.convert.num.FromUsizeU8.from steps).val = stepsOf walk.step_counts position.val := by
        simpa using steps_read
      apply WP.spec_bind (Pₘ := fun next : chains.SortedChains CAPACITY =>
        InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) next
          (longestFirst chainCount (stepsOf walk.step_counts) (stepCount.val + 1)
            ++ chainsWith (position.val + 1) (stepsOf walk.step_counts) stepCount.val) fun _ => 0)
      · split
        · rename_i same
          have same_value : stepsOf walk.step_counts position.val = stepCount.val := by rw [← steps_value, same]
          obtain ⟨value, value_is, value_values⟩ := value_read values position (by omega)
          simp only [value_is, bind_ok]
          have room := order_has_room few inside same_value
          apply WP.spec_mono (append_spec current walk key chainCount one_key pkSeed (valueOf values) _ current_order
            (by omega) position inside value value_values)
          intro next next_order
          rw [chainsWith_next, ite_eq_left same_value, ← List.append_assoc]
          exact next_order
        · rename_i different
          have different_value : ¬ stepsOf walk.step_counts position.val = stepCount.val := fun same =>
            different (UScalar.eq_of_val_eq (by rw [steps_value, same]))
          rw [WP.spec_ok, chainsWith_next, ite_eq_right different_value, List.append_nil]
          exact current_order
      · intro next next_order
        step as ⟨ after, after_is ⟩
        rw [after_is]
        exact ⟨by omega, next_order, by omega⟩
    · rename_i not_below
      have all : position.val = chainCount := by
        have : ¬ position.val < chainTotal.val := not_below
        omega
      simp only [WP.spec_ok]
      rw [longestFirst_next small, ← all]
      rw [all] at current_order ⊢
      exact current_order
  · refine ⟨by simp, ?_⟩
    have nobody : chainsWith (0#usize : Std.Usize).val (stepsOf walk.step_counts) stepCount.val = [] := by
      simp [chainsWith]
    rw [nobody, List.append_nil]
    exact in_order

/-- **The sort puts every chain in the walking order**, with its first block. -/
theorem sort_spec :
    chains.sort_longest_walks_first CAPACITY walk values ⦃ result =>
      InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) result
        (longestFirst chainCount (stepsOf walk.step_counts) 0) fun _ => 0 ⦄ := by
  unfold chains.sort_longest_walks_first
  apply WP.spec_bind (chain_count_spec walk key chainCount one_key values value_count)
  intro chainTotal total_is
  simp only [max_steps, bind_ok]
  step as ⟨ first, first_is ⟩
  unfold chains.sort_longest_walks_first_loop0
  apply loop.spec_decr_nat (fun current => current.2.val)
    (fun current => current.2.val ≤ 16 ∧
      InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) current.1
        (longestFirst chainCount (stepsOf walk.step_counts) current.2.val) fun _ => 0)
  · rintro ⟨current, stepCount⟩ ⟨count_low, current_order⟩
    unfold chains.sort_longest_walks_first_loop0.body
    dsimp only at count_low current_order ⊢
    split
    · rename_i some_left
      have positive : 0 < stepCount.val := by scalar_tac
      step as ⟨ fewer, fewer_is ⟩
      have next_count : fewer.val + 1 = stepCount.val := by omega
      apply WP.spec_bind (same_steps_spec walk key chainCount one_key pkSeed values value_count capacity chainTotal
        total_is current fewer (by omega) (by rw [next_count]; exact current_order))
      intro next next_order
      simp only [WP.spec_ok]
      exact ⟨by omega, next_order, by omega⟩
    · rename_i none_left
      have zero : stepCount.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [zero] at current_order
      exact current_order
  · refine ⟨show first.val ≤ 16 by omega, ?_⟩
    have nobody : longestFirst chainCount (stepsOf walk.step_counts) first.val = [] := by
      rw [show first.val = 16 by omega]
      exact longestFirst_none
    rw [nobody]
    exact { count := rfl, fits := by simp, position := by simp, start := by simp, block := by simp }

omit one_key value_count capacity

/-! ## One step of the chains that walk -/

/-- `&array[..stop]`, and the same to be written. -/
theorem first_elements {α : Type} {length : Std.Usize} (array : Array α length) (stop : Std.Usize)
    (inside : stop.val ≤ length.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) array
      { «end» := stop } ⦃ range => range.length = stop.val ∧
        ∀ place, place < stop.val → range.val[place]? = array.val[place]? ⦄ := by
  have array_length : array.val.length = length.val := by simp
  have bound : stop.val ≤ (Array.to_slice array).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, Slice.index_SliceIndexRangeToUsizeSliceInst]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ bound)
  rintro range ⟨range_is, range_length⟩
  refine ⟨range_length, fun place below => ?_⟩
  rw [range_is]
  simp only [List.slice, Array.to_slice, Slice.from_val, List.drop_zero, Nat.sub_zero, List.getElem?_take]
  rw [ite_eq_left below]

theorem first_elements_lent {α : Type} {length : Std.Usize} (array : Array α length) (stop : Std.Usize)
    (inside : stop.val ≤ length.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) array
      { «end» := stop } ⦃ lent => lent.1.length = stop.val ∧
        ∀ source : Slice α, source.length = stop.val → ∀ place, place < stop.val →
          (lent.2 source).val[place]? = source.val[place]? ⦄ := by
  have array_length : array.val.length = length.val := by simp
  have bound : stop.val ≤ (Array.to_slice array).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  obtain ⟨⟨lent, back⟩, lent_is, lent_values, lent_length, written⟩ :=
    value_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := stop } (Array.to_slice array) bound)
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
    lent_is, bind_tc_ok, WP.spec_ok]
  refine ⟨lent_length, fun source source_length place below => ?_⟩
  have source_list : source.val.length = stop.val := source_length
  have whole : (back source).val.length = length.val := by
    rw [written]; simp [Array.to_slice]
  rw [Array.from_slice_val _ _ whole, written]
  simp only [List.setSlice!, Array.to_slice, Slice.from_val, List.take_zero, List.nil_append]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
  exact ite_eq_left (by omega)

/-- An element of an array, read where the list has one. -/
theorem element_read {α : Type} {length : Std.Usize} (array : Array α length) (place : Std.Usize)
    (inside : place.val < length.val) :
    ∃ element, Array.index_usize array place = ok element ∧ array.val[place.val]? = some element := by
  obtain ⟨element, element_is, read⟩ := value_of_spec (Array.index_usize_spec array place (by simpa using inside))
  exact ⟨element, element_is, by rw [read]; exact List.getElem?_eq_getElem (by simpa using inside)⟩

/-- The address of the next step has the same first two words. -/
theorem next_address (keyAddress : List Nat) (chain step next : Nat) (key_length : keyAddress.length = 22) :
    (stepAddress keyAddress chain step).take 18 ++ bigEndian 4 next = stepAddress keyAddress chain next := by
  rw [stepAddress, List.take_left' (by simp [bigEndian_length, key_length])]
  rfl

/-- The hash of the block of a chain is the value it reaches with one more step. -/
theorem hash_of_a_block (keyAddress : List Nat) (starts : Nat → Nat) (valuesAt : Nat → List Nat) (chain count : Nat)
    (seed_length : pkSeed.length = 16) (key_length : keyAddress.length = 22) (value_length : (valuesAt chain).length = 16) :
    blockHash pkSeed (blockOf pkSeed keyAddress starts valuesAt chain count)
      = walked pkSeed keyAddress chain (starts chain) (valuesAt chain) (count + 1) := by
  have tail_length : (stepAddress keyAddress chain (starts chain + count)
      ++ walked pkSeed keyAddress chain (starts chain) (valuesAt chain) count).length = 38 := by
    rw [List.length_append, stepAddress_length _ _ _ key_length, walked_length _ _ _ _ _ _ value_length]
  rw [blockOf, blockHash_of_tail _ _ seed_length (by omega), walked_next, tweakableHash, List.append_assoc,
    List.append_assoc, List.append_assoc]

/-- The blocks at the places of the order, each after the steps its place and its chain say. -/
def BlocksAre {CAPACITY : Std.Usize} (keyAddress : List Nat) (starts : Nat → Nat) (valuesAt : Nat → List Nat)
    (blocks : Array (Array Std.U8 64#usize) CAPACITY) (order : List Nat) (made : Nat → Nat → Nat) : Prop :=
  ∀ slot chain : Nat, order[slot]? = some chain →
    (blocks.val[slot]?).map (fun block : Array Std.U8 64#usize => byteValues block.val)
      = some (blockOf pkSeed keyAddress starts valuesAt chain (made slot chain))

/-- The chains sorted all have a place: the count is theirs. -/
theorem sorted_count_spec {CAPACITY : Std.Usize} (sorted : chains.SortedChains CAPACITY) {keyAddress : List Nat}
    {starts : Nat → Nat} {valuesAt : Nat → List Nat} (order : List Nat) {made : Nat → Nat}
    (in_order : InOrder pkSeed keyAddress starts valuesAt sorted order made) :
    chains.SortedChains.sorted_count sorted ⦃ result => result.val = order.length ⦄ := by
  have count_is := in_order.count
  have fits := in_order.fits
  unfold chains.SortedChains.sorted_count
  apply WP.spec_mono (at_most_spec _ _)
  intro result result_is
  omega

/-- One step: the first `walkingCount` chains make it, the others stay as they are. -/
theorem step_spec {CAPACITY : Std.Usize} (sorted : chains.SortedChains CAPACITY) (hashes : tweakable.TweakableHash)
    (keyAddress : List Nat) (starts : Nat → Nat) (valuesAt : Nat → List Nat) (order : List Nat) (made after : Nat → Nat)
    (seeded : Seeded hashes pkSeed) (key_length : keyAddress.length = 22)
    (value_lengths : ∀ chain, chain ∈ order → (valuesAt chain).length = 16)
    (in_order : InOrder pkSeed keyAddress starts valuesAt sorted order made)
    (walking relativeStep : Std.Usize) (walking_inside : walking.val ≤ order.length) (few_steps : relativeStep.val < 15)
    (few_places : order.length + 8 ≤ Usize.max)
    (walkers : ∀ slot chain : Nat, order[slot]? = some chain → slot < walking.val →
      starts chain ≤ 15 ∧ made chain = relativeStep.val ∧ after chain = relativeStep.val + 1)
    (others : ∀ slot chain : Nat, order[slot]? = some chain → ¬ slot < walking.val → after chain = made chain) :
    chains.SortedChains.step sorted hashes walking relativeStep ⦃ result =>
      InOrder pkSeed keyAddress starts valuesAt result.1 order after ∧ Seeded result.2 pkSeed ⦄ := by
  have fits := in_order.fits
  unfold chains.SortedChains.step
  apply WP.spec_bind (sorted_count_spec pkSeed sorted _ in_order)
  intro sortedCount sortedCount_is
  apply WP.spec_bind (at_most_spec walking sortedCount)
  intro capped capped_is
  obtain rfl : walking = capped := UScalar.eq_of_val_eq (by omega)
  apply WP.spec_bind (first_elements sorted.blocks walking (by omega))
  rintro blocks ⟨blocks_length, blocks_read⟩
  apply WP.spec_bind (first_elements_lent sorted.outputs walking (by omega))
  rintro ⟨outputs, giveBack⟩ ⟨outputs_length, given⟩
  simp only [uncurry_apply_pair]
  dsimp only at outputs_length given
  apply WP.spec_bind (hash_blocks_within_spec hashes blocks outputs pkSeed seeded (by omega) (by omega))
  rintro ⟨hashesNext, hashed⟩ ⟨seededNext, hashed_length, all_hashed⟩
  simp only [uncurry_apply_pair]
  dsimp only at seededNext hashed_length all_hashed
  -- The outputs of the chains that walk.
  have output_at : ∀ slot chain : Nat, order[slot]? = some chain → slot < walking.val →
      ((giveBack hashed).val[slot]?).map outputValues
        = some (walked pkSeed keyAddress chain (starts chain) (valuesAt chain) (relativeStep.val + 1)) := by
    intro slot chain there walks
    have block_there := in_order.block slot chain there
    obtain ⟨_, same, _⟩ := walkers slot chain there walks
    rw [given hashed (by omega) slot walks, all_hashed slot (by omega), blocks_read slot walks]
    cases stored : sorted.blocks.val[slot]? with
    | none => rw [stored] at block_there; cases block_there
    | some block =>
      rw [stored] at block_there
      simp only [Option.map_some, Option.some.injEq] at block_there ⊢
      rw [block_there, same]
      exact hash_of_a_block pkSeed keyAddress starts valuesAt chain _ seeded.1 key_length
        (value_lengths chain (List.mem_of_getElem? there))
  -- The loop writes the next block of each of them.
  unfold chains.SortedChains.step_loop
  apply WP.spec_bind (Pₘ := fun written =>
    BlocksAre pkSeed keyAddress starts valuesAt written order fun _ chain => after chain)
  · apply loop.spec_decr_nat (fun current => walking.val - current.2.val)
      (fun current => current.2.val ≤ walking.val ∧ BlocksAre pkSeed keyAddress starts valuesAt current.1 order
        fun slot chain => if slot < current.2.val then after chain else made chain)
    · rintro ⟨current, slot⟩ ⟨slot_low, written⟩
      unfold chains.SortedChains.step_loop.body
      dsimp only at slot_low written ⊢
      split
      · rename_i below
        have walks : slot.val < walking.val := below
        have in_the_order : slot.val < order.length := by omega
        obtain ⟨chain, there⟩ : ∃ chain, order[slot.val]? = some chain := ⟨_, List.getElem?_eq_getElem in_the_order⟩
        obtain ⟨start_low, made_is, after_is⟩ := walkers slot.val chain there walks
        obtain ⟨start, start_is, start_read⟩ := element_read sorted.start_indexes slot (by omega)
        have start_value : start.val = starts chain := by
          have := in_order.start slot.val chain there
          rw [start_read] at this
          simpa using this
        obtain ⟨block, block_is, block_read⟩ := element_read current slot (by omega)
        have block_value : byteValues block.val = blockOf pkSeed keyAddress starts valuesAt chain (made chain) := by
          have := written slot.val chain there
          dsimp only at this
          rw [block_read, ite_eq_right (by omega)] at this
          simpa using this
        obtain ⟨output, output_is, output_read⟩ := element_read (giveBack hashed) slot (by omega)
        have output_value : byteValues output.val
            = walked pkSeed keyAddress chain (starts chain) (valuesAt chain) (relativeStep.val + 1) := by
          have := output_at slot.val chain there walks
          rw [output_read] at this
          simpa [outputValues] using this
        have relative_value : (UScalar.cast .U32 relativeStep).val = relativeStep.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (show relativeStep.val < 2 ^ 32 by omega)
        have wide_start : (core.convert.num.FromU32U8.from start).val = starts chain := by simpa using start_value
        simp only [start_is, bind_ok, lift]
        step as ⟨ sum, sum_is ⟩
        step as ⟨ nextIndex, nextIndex_is ⟩
        simp only [Array.index_mut_usize, block_is, bind_tc_ok, bind_ok, uncurry_apply_pair, output_is]
        have chain_value_length := value_lengths chain (List.mem_of_getElem? there)
        apply WP.spec_bind (set_chain_step_spec block nextIndex output _ _ (by rw [block_value]; rfl)
          (stepAddress_length _ _ _ key_length) (walked_length _ _ _ _ _ _ chain_value_length))
        intro nextBlock nextBlock_is
        step as ⟨ next, next_is ⟩
        have nextBlock_value : byteValues nextBlock.val = blockOf pkSeed keyAddress starts valuesAt chain (after chain) := by
          rw [nextBlock_is, output_value, next_address _ _ _ _ key_length, after_is, blockOf]
          congr 3
          omega
        refine ⟨by omega, fun other otherChain other_there => ?_, by omega⟩
        dsimp only
        rw [Array.set_val_eq, List.getElem?_set]
        by_cases here : slot.val = other
        · subst here
          rw [there] at other_there
          cases other_there
          rw [ite_eq_left rfl, ite_eq_left (by simpa using (by omega : slot.val < CAPACITY.val)), ite_eq_left (by omega),
            Option.map_some, nextBlock_value]
        · rw [ite_eq_right here, written other otherChain other_there]
          dsimp only
          congr 2
          split <;> split <;> first | rfl | omega
      · rename_i not_below
        have all : slot.val = walking.val := by
          have : ¬ slot.val < walking.val := not_below
          omega
        simp only [WP.spec_ok]
        intro other otherChain other_there
        rw [written other otherChain other_there]
        dsimp only
        rw [all]
        split
        · rfl
        · rename_i stays
          rw [others other otherChain other_there stays]
    · refine ⟨by simp, fun slot chain there => ?_⟩
      dsimp only
      rw [ite_eq_right (by simp)]
      exact in_order.block slot chain there
  · intro written written_is
    simp only [WP.spec_ok]
    exact ⟨⟨in_order.count, fits, in_order.position, in_order.start, written_is⟩, seededNext⟩

/-! ## The whole walk -/

/-- How many of its steps a chain has made once every chain was offered `offered` of them. -/
def madeAfter (steps : Nat → Nat) (offered chain : Nat) : Nat := min offered (steps chain)

/-- What the values are before a chain gets its own back, and after. -/
def GivenBack (keyAddress : List Nat) (starts steps : Nat → Nat) (before : Nat → List Nat)
    (values : Slice (Array Std.U8 16#usize)) (order : List Nat) (chainCount : Nat) : Prop :=
  values.length = chainCount ∧ ∀ chain, chain < chainCount → valueOf values chain
    = if chain ∈ order then walked pkSeed keyAddress chain (starts chain) (before chain) (steps chain) else before chain

theorem value_written (values : Slice (Array Std.U8 16#usize)) (place : Std.Usize) (value : Array Std.U8 16#usize)
    (chain : Nat) (inside : place.val < values.length) :
    valueOf (values.set place value) chain = if place.val = chain then byteValues value.val else valueOf values chain := by
  have inside_list : place.val < values.val.length := inside
  simp only [valueOf, Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set, inside_list,
    ↓reduceIte]
  split <;> simp [outputValues]

theorem valueOf_length (values : Slice (Array Std.U8 16#usize)) (chain : Nat) (inside : chain < values.length) :
    (valueOf values chain).length = 16 := by
  have inside_list : chain < values.val.length := inside
  rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside_list]
  simp only [Option.map_some, Option.getD_some, outputValues]
  exact byteValues_array_length _

include one_key value_count capacity

omit one_key value_count capacity in
/-- The number of a chain is a byte of `positions`. -/
theorem chain_count_small (sorted : chains.SortedChains CAPACITY) (steps made : Nat → Nat) (starts : Nat → Nat)
    (valuesAt : Nat → List Nat) (keyAddress : List Nat) (few : ∀ chain, chain < chainCount → steps chain ≤ 15)
    (in_order : InOrder pkSeed keyAddress starts valuesAt sorted (longestFirst chainCount steps 0) made) :
    chainCount ≤ 256 := by
  by_contra many
  have member : 256 ∈ longestFirst chainCount steps 0 := mem_longestFirst.mpr ⟨by omega, Nat.zero_le _, few _ (by omega)⟩
  obtain ⟨slot, there⟩ := List.getElem?_of_mem member
  have place := in_order.position slot 256 there
  obtain ⟨byte, _, byte_is⟩ := Option.map_eq_some_iff.mp place
  have small : byte.val < 256 := by scalar_tac
  omega

omit capacity in
/-- The walk on sorted chains, from the first step to the last. -/
theorem walk_loop_spec (hashes : tweakable.TweakableHash) (seeded : Seeded hashes pkSeed)
    (sorted : chains.SortedChains CAPACITY)
    (in_order : InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) sorted
      (longestFirst chainCount (stepsOf walk.step_counts) 0) fun _ => 0)
    (counts : Array Std.Usize 15#usize)
    (counts_are : ∀ step, countAt counts step = walkingCount chainCount (stepsOf walk.step_counts) step) :
    chains.sort_and_walk_loop hashes sorted counts 0#usize ⦃ result =>
      Seeded result.1 pkSeed ∧ InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) result.2
        (longestFirst chainCount (stepsOf walk.step_counts) 0) (stepsOf walk.step_counts) ⦄ := by
  have key_length := addressValues_length key
  have few : ∀ chain, chain < chainCount → stepsOf walk.step_counts chain ≤ 15 := fun chain inside => by
    have := one_key.within chain inside
    omega
  have order_size := order_length few
  have few_places : (longestFirst chainCount (stepsOf walk.step_counts) 0).length + 8 ≤ Usize.max := by
    have := chain_count_small chainCount pkSeed sorted _ _ _ _ _ few in_order
    rw [order_size]; scalar_tac
  have in_the_walk : ∀ slot chain : Nat, (longestFirst chainCount (stepsOf walk.step_counts) 0)[slot]? = some chain →
      chain < chainCount := fun slot chain there => (mem_longestFirst.mp (List.mem_of_getElem? there)).1
  unfold chains.sort_and_walk_loop
  apply loop.spec_decr_nat (fun current => 15 - current.2.2.val)
    (fun current => current.2.2.val ≤ 15 ∧ Seeded current.1 pkSeed ∧
      InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) current.2.1
        (longestFirst chainCount (stepsOf walk.step_counts) 0) (madeAfter (stepsOf walk.step_counts) current.2.2.val))
  · rintro ⟨currentHashes, current, step⟩ ⟨step_low, current_seeded, current_order⟩
    unfold chains.sort_and_walk_loop.body
    dsimp only at step_low current_seeded current_order ⊢
    simp only [max_steps, bind_ok]
    split
    · rename_i below
      have step_below : step.val < 15 := by scalar_tac
      obtain ⟨walking, walking_is, walking_read⟩ := count_read counts step step_below
      rw [counts_are] at walking_read
      have walking_low := walkingCount_le (chains := chainCount) (steps := stepsOf walk.step_counts) step.val
      simp only [walking_is, bind_ok]
      apply WP.spec_bind (step_spec pkSeed current currentHashes _ _ _ _ _ (madeAfter (stepsOf walk.step_counts) (step.val + 1))
        current_seeded key_length
        (fun chain member => valueOf_length values chain (by
          have := (mem_longestFirst.mp member).1
          omega))
        current_order walking step (by omega) step_below few_places
        (fun slot chain there walks => by
          have inside := in_the_walk slot chain there
          have enough := (walks_iff few (by omega) there).mp (by omega)
          have := one_key.within chain inside
          unfold madeAfter
          omega)
        (fun slot chain there stays => by
          have none_left := (not_iff_not.mpr (walks_iff few (by omega) there)).mp (by omega)
          unfold madeAfter
          omega))
      rintro ⟨next, nextHashes⟩ ⟨next_order, next_seeded⟩
      simp only [uncurry_apply_pair]
      step as ⟨ after, after_is ⟩
      rw [after_is]
      exact ⟨by omega, next_seeded, next_order, by omega⟩
    · rename_i not_below
      have all : step.val = 15 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨current_seeded, ⟨current_order.count, current_order.fits, current_order.position, current_order.start,
        fun slot chain there => ?_⟩⟩
      have made_all : madeAfter (stepsOf walk.step_counts) step.val chain = stepsOf walk.step_counts chain := by
        have := few chain (in_the_walk slot chain there)
        unfold madeAfter
        omega
      rw [← made_all]
      exact current_order.block slot chain there
  · refine ⟨by simp, seeded, ?_⟩
    have nothing_made : madeAfter (stepsOf walk.step_counts) (0#usize : Std.Usize).val = fun _ => 0 := by
      funext chain
      simp [madeAfter]
    rw [nothing_made]
    exact in_order

omit one_key capacity in
/-- Each value goes back to the place its chain had. -/
theorem give_back_spec (sorted : chains.SortedChains CAPACITY)
    (in_order : InOrder pkSeed (addressValues key) (startOf walk) (valueOf values) sorted
      (longestFirst chainCount (stepsOf walk.step_counts) 0) (stepsOf walk.step_counts)) :
    chains.SortedChains.give_back sorted values ⦃ result =>
      GivenBack pkSeed (addressValues key) (startOf walk) (stepsOf walk.step_counts) (valueOf values) result
        (longestFirst chainCount (stepsOf walk.step_counts) 0) chainCount ⦄ := by
  have key_length := addressValues_length key
  have count_is := in_order.count
  have fits := in_order.fits
  set order := longestFirst chainCount (stepsOf walk.step_counts) 0 with order_is
  unfold chains.SortedChains.give_back
  apply WP.spec_bind (sorted_count_spec pkSeed sorted order in_order)
  intro sortedCount sortedCount_is
  unfold chains.SortedChains.give_back_loop
  apply loop.spec_decr_nat (fun current => order.length - current.2.val)
    (fun current => current.2.val ≤ order.length ∧
      GivenBack pkSeed (addressValues key) (startOf walk) (stepsOf walk.step_counts) (valueOf values) current.1
        (order.take current.2.val) chainCount)
  · rintro ⟨current, slot⟩ ⟨slot_low, current_length, given⟩
    unfold chains.SortedChains.give_back_loop.body
    dsimp only at slot_low current_length given ⊢
    split
    · rename_i below
      have in_the_order : slot.val < order.length := by scalar_tac
      obtain ⟨chain, there⟩ : ∃ chain, order[slot.val]? = some chain := ⟨_, List.getElem?_eq_getElem in_the_order⟩
      have inside : chain < chainCount := (mem_longestFirst.mp (List.mem_of_getElem? there)).1
      have value_length := valueOf_length values chain (by omega)
      obtain ⟨block, block_is, block_read⟩ := element_read sorted.blocks slot (by omega)
      have block_value := in_order.block slot.val chain there
      rw [block_read, Option.map_some, Option.some.injEq] at block_value
      obtain ⟨value, value_is, value_reached⟩ := value_of_spec (chain_value_spec block _ _ block_value
        (stepAddress_length _ _ _ key_length) (walked_length _ _ _ _ _ _ value_length))
      obtain ⟨position, position_is, position_read⟩ := element_read sorted.positions slot (by omega)
      have position_value := in_order.position slot.val chain there
      rw [position_read, Option.map_some, Option.some.injEq] at position_value
      have wide_position : (core.convert.num.FromUsizeU8.from position).val = chain := by simpa using position_value
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Slice.update_spec current
        (core.convert.num.FromUsizeU8.from position) value (by omega))
      have has_value : core.convert.num.FromUsizeU8.from position < Slice.len current := by
        show (core.convert.num.FromUsizeU8.from position).val < (Slice.len current).val
        rw [Slice.len_val]
        omega
      simp only [position_is, bind_ok, lift]
      rw [ite_eq_left has_value]
      simp only [block_is, value_is, updated_is, bind_ok]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, ⟨by rw [updated_value]; simpa using current_length, fun other other_inside => ?_⟩, by omega⟩
      rw [updated_value, value_written _ _ _ _ (by omega), wide_position, next_is, List.take_add_one, there,
        given other other_inside]
      by_cases here : chain = other
      · subst here
        simp [value_reached]
      · have not_last : ¬ other = chain := fun same => here same.symm
        simp [here, not_last]
    · rename_i not_below
      have all : slot.val = order.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [all, List.take_length] at given
      exact ⟨current_length, given⟩
  · refine ⟨by simp, value_count, fun chain inside => ?_⟩
    simp

/-- **Every chain reaches the value of the BIP**, all of them walking together. -/
theorem sort_and_walk_spec (hashes : tweakable.TweakableHash) (seeded : Seeded hashes pkSeed) :
    chains.sort_and_walk CAPACITY hashes walk values ⦃ result =>
      Seeded result.2.1 pkSeed ∧ result.2.2.length = chainCount ∧
      ∀ chain, chain < chainCount → valueOf result.2.2 chain
        = walked pkSeed (addressValues key) chain (startOf walk chain) (valueOf values chain)
            (stepsOf walk.step_counts chain) ⦄ := by
  have few_chains := one_key.few_chains
  have in_one_key := one_key.in_one_key
  have few : ∀ chain, chain < chainCount → stepsOf walk.step_counts chain ≤ 15 := fun chain inside => by
    have := one_key.within chain inside
    omega
  unfold chains.sort_and_walk
  -- The checks of the lengths.
  have enough : Slice.len values ≤ CAPACITY := by scalar_tac
  have same_starts : Slice.len values = Slice.len walk.start_indexes := by
    apply UScalar.eq_of_val_eq
    have := one_key.start_count
    simp only [Slice.len_val]
    omega
  have same_steps : Slice.len values = Slice.len walk.step_counts := by
    apply UScalar.eq_of_val_eq
    have := one_key.step_count
    simp only [Slice.len_val]
    omega
  have one_address : (Slice.len walk.key_addresses).val = 1 := by simp [one_key.key_address]
  obtain ⟨addressed, addressed_is, addressed_value⟩ := value_of_spec (Usize.mul_spec
    (x := Slice.len walk.key_addresses) (y := walk.chains_per_key) (by rw [one_address]; scalar_tac))
  have all_addressed : addressed ≥ Slice.len values := by
    have : (Slice.len values).val = chainCount := by simp only [Slice.len_val]; omega
    have : (Slice.len values).val ≤ addressed.val := by rw [addressed_value, one_address]; omega
    scalar_tac
  simp only [massert, ite_eq_left enough, ite_eq_left same_starts, ite_eq_left same_steps, addressed_is,
    ite_eq_left all_addressed, bind_ok]
  apply WP.spec_bind (sort_spec walk key chainCount one_key pkSeed values value_count capacity)
  intro sorted sorted_order
  apply WP.spec_bind (walking_counts_spec walk.step_counts (by rw [one_key.step_count]; exact few_chains)
    (by rw [one_key.step_count]; exact few))
  intro counts counts_are
  rw [one_key.step_count] at counts_are
  apply WP.spec_bind (walk_loop_spec walk key chainCount one_key pkSeed values value_count hashes seeded
    sorted sorted_order counts counts_are)
  rintro ⟨lastHashes, last⟩ ⟨last_seeded, last_order⟩
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (give_back_spec walk key chainCount pkSeed values value_count last last_order)
  rintro result ⟨result_length, given⟩
  simp only [WP.spec_ok]
  refine ⟨last_seeded, result_length, fun chain inside => ?_⟩
  rw [given chain inside, ite_eq_left]
  exact mem_longestFirst.mpr ⟨inside, Nat.zero_le _, few chain inside⟩

theorem walk_public_chains_spec (hashes : tweakable.TweakableHash) (seeded : Seeded hashes pkSeed) :
    chains.walk_public_chains CAPACITY hashes walk values ⦃ result =>
      Seeded result.1 pkSeed ∧ result.2.length = chainCount ∧
      ∀ chain, chain < chainCount → valueOf result.2 chain
        = walked pkSeed (addressValues key) chain (startOf walk chain) (valueOf values chain)
            (stepsOf walk.step_counts chain) ⦄ := by
  unfold chains.walk_public_chains
  apply WP.spec_bind (sort_and_walk_spec walk key chainCount one_key pkSeed values value_count capacity hashes seeded)
  rintro ⟨sorted, lastHashes, last⟩ reached
  simp only [uncurry_apply_pair, WP.spec_ok]
  exact reached

end ShrincsProofs.Rust.Chains
