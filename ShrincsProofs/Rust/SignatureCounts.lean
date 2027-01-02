/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The blocks counted for the parts of a signature, as Aeneas translated them: the chains that walk together
(`src/chains.rs`), the two one-time signatures (`src/wots.rs`), the trees (`src/trees.rs`) and the hypertree
(`src/verify.rs`).
-/
import ShrincsProofs.Rust.Hypertree
import ShrincsProofs.Rust.StreamCounts

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Chains ShrincsProofs.Rust.Copies
open ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.EngineCounts ShrincsProofs.Rust.HashValues
open ShrincsProofs.Rust.Returned ShrincsProofs.Rust.StatelessDigest ShrincsProofs.Rust.StreamCounts
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.WotsC

namespace ShrincsProofs.Rust.SignatureCounts

open bitcoin2050_shrincs

/-! ## The steps of chains that walk together -/

/-- The steps made by all the chains, before the turn `turns` of the walk. -/
def stepsBefore (chains : Nat) (steps : Nat → Nat) (turns : Nat) : Nat :=
  ((List.range turns).map (walkingCount chains steps)).sum

theorem stepsBefore_next (chains : Nat) (steps : Nat → Nat) (turns : Nat) :
    stepsBefore chains steps (turns + 1) = stepsBefore chains steps turns + walkingCount chains steps turns := by
  simp [stepsBefore, List.range_succ]

/-- One chain more: as many steps more as it makes before this turn. -/
theorem stepsBefore_next_chain (chains : Nat) (steps : Nat → Nat) (turns : Nat) :
    stepsBefore (chains + 1) steps turns = stepsBefore chains steps turns + min turns (steps chains) := by
  induction turns with
  | zero => simp [stepsBefore]
  | succ turns induction_hypothesis =>
    rw [stepsBefore_next, stepsBefore_next, induction_hypothesis, walkingCount_next]
    split <;> omega

/-- Counted turn after turn or chain after chain, the steps are the same. -/
theorem stepsBefore_all (chains : Nat) (steps : Nat → Nat) (few : ∀ chain, chain < chains → steps chain ≤ 15) :
    stepsBefore chains steps 15 = ((List.range chains).map steps).sum := by
  induction chains with
  | zero => rfl
  | succ chains induction_hypothesis =>
    have last_few := few chains (by omega)
    rw [stepsBefore_next_chain, induction_hypothesis fun chain inside => few chain (by omega), List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega

/-- One turn: a block for each chain that still walks. -/
theorem step_counted {CAPACITY : Std.Usize} {sorted : chains.SortedChains CAPACITY} {hashes : tweakable.TweakableHash}
    {walking relativeStep : Std.Usize} (all_sorted : walking.val ≤ sorted.count.val)
    (room : sorted.count.val ≤ CAPACITY.val) {answer : chains.SortedChains CAPACITY × tweakable.TweakableHash}
    (returned : chains.SortedChains.step sorted hashes walking relativeStep = ok answer) :
    answer.1.count = sorted.count ∧ Counted hashes.hashing answer.2.hashing walking.val := by
  unfold chains.SortedChains.step chains.SortedChains.sorted_count at returned
  obtain ⟨sortedCount, sortedCount_is, returned⟩ := first_part returned
  have sortedCount_value := kept (at_most_spec _ _) sortedCount_is
  obtain ⟨capped, capped_is, returned⟩ := first_part returned
  have capped_value := kept (at_most_spec _ _) capped_is
  obtain ⟨blocks, blocks_are, returned⟩ := first_part returned
  have blocks_length := (kept (first_elements sorted.blocks capped (by omega)) blocks_are).1
  obtain ⟨⟨outputs, giveBack⟩, _, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨hashes1, hashed⟩, hashed_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨nextBlocks, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  subst returned
  refine ⟨rfl, ?_⟩
  have counted := hash_blocks_counted hashed_is
  rwa [blocks_length, show capped.val = walking.val by omega] at counted

/-- The fifteen turns of the walk. -/
theorem walk_loop_counted {CAPACITY : Std.Usize} {sorted : chains.SortedChains CAPACITY}
    {hashes : tweakable.TweakableHash} {counts : Array Std.Usize 15#usize} {chainCount : Nat} {steps : Nat → Nat}
    (sorted_count : sorted.count.val = chainCount) (room : chainCount ≤ CAPACITY.val)
    (counts_are : ∀ step, countAt counts step = walkingCount chainCount steps step)
    {answer : tweakable.TweakableHash × chains.SortedChains CAPACITY}
    (returned : chains.sort_and_walk_loop hashes sorted counts 0#usize = ok answer) :
    Counted hashes.hashing answer.1.hashing (stepsBefore chainCount steps 15) := by
  unfold chains.sort_and_walk_loop at returned
  refine loop_kept
    (fun current : tweakable.TweakableHash × chains.SortedChains CAPACITY × Std.Usize =>
      current.2.2.val ≤ 15 ∧ current.2.1.count.val = chainCount ∧
        Counted hashes.hashing current.1.hashing (stepsBefore chainCount steps current.2.2.val))
    (fun last => Counted hashes.hashing last.1.hashing (stepsBefore chainCount steps 15)) ?_
    ⟨by simp, sorted_count, counted_nothing hashes.hashing⟩ returned
  rintro ⟨currentHashes, current, step⟩ next ⟨step_low, current_count, counted⟩ returned
  unfold chains.sort_and_walk_loop.body at returned
  dsimp only at step_low current_count counted
  simp only [max_steps, bind_ok] at returned
  split at returned
  · rename_i below
    have step_below : step.val < 15 := by scalar_tac
    obtain ⟨walking, walking_is, walking_read⟩ := count_read counts step step_below
    rw [counts_are] at walking_read
    have walking_low := walkingCount_le (chains := chainCount) (steps := steps) step.val
    simp only [walking_is, bind_ok] at returned
    obtain ⟨⟨nextSorted, nextHashes⟩, step_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨same_count, step_count⟩ := step_counted (by omega) (by omega) step_is
    obtain ⟨nextStep, nextStep_is, returned⟩ := first_part returned
    have nextStep_value : nextStep.val = step.val + 1 := by
      have sum_is := kept (Usize.add_spec (x := step) (y := 1#usize) (by scalar_tac)) nextStep_is
      simpa using sum_is
    rw [Result.ok.injEq] at returned
    subst returned
    dsimp only at same_count step_count ⊢
    refine ⟨by omega, by rw [same_count]; exact current_count, ?_⟩
    rw [nextStep_value, stepsBefore_next, ← walking_read]
    exact counted.and_then step_count
  · rename_i not_below
    have all : step.val = 15 := by scalar_tac
    rw [Result.ok.injEq] at returned
    subst returned
    rwa [all] at counted

/-- **`walk_public_chains` counts one block for each step of each chain.** -/
theorem walk_public_chains_counted {CAPACITY : Std.Usize} {walk : chains.ChainWalk} {key : address.Address}
    {chainCount : Nat} (one_key : OneKey walk key chainCount) {values : Slice (Array Std.U8 16#usize)}
    (value_count : values.length = chainCount) (capacity : chainCount ≤ CAPACITY.val)
    {hashes : tweakable.TweakableHash} {answer : tweakable.TweakableHash × Slice (Array Std.U8 16#usize)}
    (returned : chains.walk_public_chains CAPACITY hashes walk values = ok answer) :
    Counted hashes.hashing answer.1.hashing ((List.range chainCount).map (stepsOf walk.step_counts)).sum := by
  have few : ∀ chain, chain < chainCount → stepsOf walk.step_counts chain ≤ 15 := fun chain inside => by
    have := one_key.within chain inside
    omega
  unfold chains.walk_public_chains chains.sort_and_walk at returned
  obtain ⟨⟨last, lastHashes, lastValues⟩, walked_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair, Result.ok.injEq] at returned
  subst returned
  -- The checks of the lengths passed.
  obtain ⟨_, _, returned⟩ := first_part walked_is
  obtain ⟨_, _, returned⟩ := first_part returned
  obtain ⟨_, _, returned⟩ := first_part returned
  obtain ⟨_, _, returned⟩ := first_part returned
  obtain ⟨_, _, returned⟩ := first_part returned
  obtain ⟨sorted, sorted_is, returned⟩ := first_part returned
  -- The sort does not look at `pk_seed`: any will do.
  have sorted_count := (kept (sort_spec walk key chainCount one_key [] values value_count capacity) sorted_is).count
  rw [order_length few] at sorted_count
  obtain ⟨counts, counts_is, returned⟩ := first_part returned
  have counts_are := kept (walking_counts_spec walk.step_counts
    (by rw [one_key.step_count]; exact one_key.few_chains) (by rw [one_key.step_count]; exact few)) counts_is
  rw [one_key.step_count] at counts_are
  obtain ⟨⟨hashes1, sorted1⟩, loop_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨given, _, returned⟩ := first_part returned
  simp only [Result.ok.injEq, Prod.mk.injEq] at returned
  obtain ⟨_, rfl, _⟩ := returned
  have counted := walk_loop_counted sorted_count capacity counts_are loop_is
  rwa [stepsBefore_all _ _ few] at counted

/-! ## One-time signatures -/

/-- The steps left, read from the array that holds them. -/
theorem steps_left_sum {CHAINS : Std.Usize} {starts stepCounts : Array Std.U8 CHAINS}
    (stepCounts_are : ∀ chain, chain < CHAINS.val →
      (byteValues stepCounts.val).getD chain 0 = 15 - (byteValues starts.val).getD chain 0) :
    ((List.range CHAINS.val).map (stepsOf (Array.to_slice stepCounts))).sum = stepsLeft (byteValues starts.val) := by
  have starts_length : (byteValues starts.val).length = CHAINS.val := by rw [byteValues_length]; simp
  have same : (List.range CHAINS.val).map (stepsOf (Array.to_slice stepCounts))
      = (byteValues starts.val).map fun index => chainLastIndex - index := by
    apply List.ext_getElem
    · simp [starts_length]
    · intro chain inside inside_starts
      have chain_inside : chain < CHAINS.val := by simpa using inside
      have here : chain < (byteValues starts.val).length := by omega
      simp only [List.getElem_map, List.getElem_range, stepsOf, to_slice_values]
      rw [stepCounts_are chain chain_inside, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem here]
      rfl
  rw [stepsLeft, same]

/-- Indexes of a constant sum leave a constant number of steps. -/
theorem stepsLeft_of_sum (indexes : List Nat) (low : ∀ index ∈ indexes, index ≤ 15) :
    stepsLeft indexes = indexes.length * 15 - indexSum indexes ∧ indexSum indexes ≤ indexes.length * 15 := by
  have sum_is : indexSum indexes = indexes.sum := by
    rw [indexSum, List.sum_eq_foldl]
  rw [sum_is]
  induction indexes with
  | nil => simp [stepsLeft]
  | cons index others induction_hypothesis =>
    obtain ⟨left, bounded⟩ := induction_hypothesis (fun other member => low other (by simp [member]))
      (by rw [indexSum, List.sum_eq_foldl])
    have here := low index (by simp)
    simp only [stepsLeft, chainLastIndex, List.map_cons, List.sum_cons, List.length_cons] at left ⊢
    omega

/-- **`wots_tw_public_key_from_signature` counts the steps left to its 35 chains, then the public key.** -/
theorem wots_tw_counted {hashes : tweakable.TweakableHash} {chainValues : Array (Array Std.U8 16#usize) 35#usize}
    {message : Array Std.U8 16#usize} {keyPair : wots.WotsTwKeyPair}
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : wots.wots_tw_public_key_from_signature hashes chainValues message keyPair = ok answer) :
    Counted hashes.hashing answer.2.hashing
      (stepsLeft (wotsTwMessageToIndexes (byteValues message.val)) + tweakableBlocks 560) := by
  have chain_count : params.WOTS_TW_CHAIN_COUNT.val = 35 := by simp [params.WOTS_TW_CHAIN_COUNT]
  have last_index : params.WOTS_TW_CHAIN_LAST_INDEX.val = 15 := by simp [params.WOTS_TW_CHAIN_LAST_INDEX]
  rcases KeySteps.wots_tw_steps hashes chainValues message keyPair with steps_are | ⟨key, after, given, ⟨_, counted⟩, _⟩
  swap
  · rw [given, Result.ok.injEq] at returned
    rwa [← returned]
  rw [steps_are] at returned
  unfold KeySteps.twKeySteps at returned
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair] at returned
  obtain ⟨starts, starts_is, returned⟩ := first_part returned
  have starts_are := kept (Checksums.wots_tw_message_to_indexes_spec message) starts_is
  change byteValues starts.val = wotsTwMessageToIndexes (byteValues message.val) at starts_are
  have start_low : ∀ chain, (byteValues starts.val).getD chain 0 ≤ 15 := fun chain => by
    rw [starts_are]
    exact Checksums.message_index_le _ chain
  obtain ⟨stepCounts, stepCounts_is, returned⟩ := first_part returned
  have stepCounts_are := kept (remaining_steps_spec starts params.WOTS_TW_CHAIN_LAST_INDEX
    (by rw [last_index]; exact start_low)) stepCounts_is
  rw [last_index] at stepCounts_are
  obtain ⟨keyAddress, _, returned⟩ := first_part returned
  obtain ⟨⟨hashes1, tips⟩, walked_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨publicKeyAddress, _, returned⟩ := first_part returned
  obtain ⟨joined, _, returned⟩ := first_part returned
  have walked_counted := walk_public_chains_counted
    (one_key_of_starts keyAddress params.WOTS_TW_CHAIN_COUNT (by simp) (by rw [chain_count]; simp) start_low
      stepCounts_are)
    (by simp [Array.to_slice]) (by simp) walked_is
  rw [steps_left_sum stepCounts_are, starts_are] at walked_counted
  have key_counted := compress_values_counted returned
  rw [to_slice_length] at key_counted
  exact walked_counted.and_then key_counted

/-- **`wots_c_public_key_from_signature` counts the counter, 240 steps and the public key**, once it gives a key. -/
theorem wots_c_counted {hashes : tweakable.TweakableHash} {signature : wots.WotsCSignature}
    {messageDigest : Array Std.U8 32#usize} {leaf : address.AddressPrefix} {publicKey : Array Std.U8 16#usize}
    {after : tweakable.TweakableHash}
    (returned : wots.wots_c_public_key_from_signature hashes signature messageDigest leaf
      = ok (core.result.Result.Ok publicKey, after)) :
    Counted hashes.hashing after.hashing (grindBlocks + 240 + tweakableBlocks 512) := by
  have chain_count : params.WOTS_C_CHAIN_COUNT.val = 32 := by simp [params.WOTS_C_CHAIN_COUNT]
  have last_index : params.WOTS_C_CHAIN_LAST_INDEX.val = 15 := by simp [params.WOTS_C_CHAIN_LAST_INDEX]
  rcases KeySteps.wots_c_steps hashes signature messageDigest leaf
    with steps_are | ⟨_, grindHash, hashes1, starts, key, last, _, hash_is, starts_are, given, ⟨_, counted⟩, _⟩
  swap
  · rw [given, Result.ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl⟩ := returned
    have found_is := kept (Checksums.wots_c_constant_sum_indexes_spec grindHash) starts_are
    change some (byteValues starts.val) = wotsCConstantSumIndexes (byteValues grindHash.val) at found_is
    obtain ⟨all_low, sum_is⟩ := Checksums.constant_sum_indexes found_is
    have starts_length : (byteValues starts.val).length = 32 := by rw [byteValues_length]; simp
    rw [(stepsLeft_of_sum _ all_low).1, starts_length, sum_is] at counted
    exact (grind_hash_counted hash_is).and_then counted
  rw [steps_are] at returned
  unfold KeySteps.cKeySteps at returned
  obtain ⟨grindAddress, _, returned⟩ := first_part returned
  obtain ⟨⟨grindHashValue, hashes1⟩, grind_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have grind_counted := grind_hash_counted grind_is
  obtain ⟨found, found_is, returned⟩ := first_part returned
  have found_value := kept (Checksums.wots_c_constant_sum_indexes_spec grindHashValue) found_is
  change found.map (fun chainIndexes : Array Std.U8 32#usize => byteValues chainIndexes.val)
    = wotsCConstantSumIndexes (byteValues grindHashValue.val) at found_value
  cases found with
  | none => simp at returned
  | some starts =>
    obtain ⟨all_low, sum_is⟩ := Checksums.constant_sum_indexes found_value
    have start_low : ∀ chain, (byteValues starts.val).getD chain 0 ≤ 15 := fun chain => by
      rw [List.getD_eq_getElem?_getD]
      cases read : (byteValues starts.val)[chain]? with
      | none => simp
      | some index => exact all_low index (List.mem_of_getElem? read)
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair] at returned
    obtain ⟨stepCounts, stepCounts_is, returned⟩ := first_part returned
    have stepCounts_are := kept (remaining_steps_spec starts params.WOTS_C_CHAIN_LAST_INDEX
      (by rw [last_index]; exact start_low)) stepCounts_is
    rw [last_index] at stepCounts_are
    obtain ⟨keyAddress, _, returned⟩ := first_part returned
    obtain ⟨firstValues, _, returned⟩ := first_part returned
    obtain ⟨⟨hashes2, tips⟩, walked_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨publicKeyAddress, _, returned⟩ := first_part returned
    obtain ⟨joined, _, returned⟩ := first_part returned
    obtain ⟨⟨key, hashes3⟩, key_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨_, rfl⟩ := returned
    have walked_counted := walk_public_chains_counted
      (one_key_of_starts keyAddress params.WOTS_C_CHAIN_COUNT (by simp) (by rw [chain_count]; simp) start_low
        stepCounts_are)
      (by simp [Array.to_slice]) (by simp) walked_is
    have starts_length : (byteValues starts.val).length = 32 := by rw [byteValues_length]; simp
    rw [steps_left_sum stepCounts_are, (stepsLeft_of_sum _ all_low).1, starts_length, sum_is] at walked_counted
    have key_counted := compress_values_counted key_is
    rw [to_slice_length] at key_counted
    exact (grind_counted.and_then walked_counted).and_then key_counted

/-! ## Trees -/

/-- **`xmss_root_from_leaf` counts nine nodes.** -/
theorem xmss_root_counted {hashes : tweakable.TweakableHash} {leaf : Array Std.U8 16#usize} {keypairIndex : Std.U32}
    {tree : address.AddressPrefix} {path : Array (Array Std.U8 16#usize) 9#usize}
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : trees.xmss_root_from_leaf hashes leaf keypairIndex tree path = ok answer) :
    Counted hashes.hashing answer.2.hashing (9 * nodeBlocks) := by
  have height := tree_height
  rcases KeySteps.xmss_steps hashes leaf keypairIndex tree path with steps_are | ⟨root, after, given, ⟨_, counted⟩, _⟩
  swap
  · rw [given, Result.ok.injEq] at returned
    rwa [← returned]
  rw [steps_are] at returned
  unfold trees.xmss_root_from_leaf_loop at returned
  refine loop_kept
    (fun current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U32 =>
      current.2.2.val ≤ 9 ∧ Counted hashes.hashing current.1.hashing (current.2.2.val * nodeBlocks))
    (fun last => Counted hashes.hashing last.2.hashing (9 * nodeBlocks)) ?_
    ⟨by simp, by simpa using counted_nothing hashes.hashing⟩ returned
  rintro ⟨currentHashes, node, level⟩ next ⟨level_low, counted⟩ returned
  unfold trees.xmss_root_from_leaf_loop.body at returned
  dsimp only at level_low counted returned
  split at returned
  · rename_i below
    have inside : level.val < 9 := by
      have : level.val < params.SPHX_XMSS_HEIGHT.val := below
      omega
    simp only [lift, bind_ok] at returned
    obtain ⟨sibling, _, returned⟩ := first_part returned
    obtain ⟨parentHeight, parentHeight_is, returned⟩ := first_part returned
    have parentHeight_value : parentHeight.val = level.val + 1 := by
      have sum_is := kept (U32.add_spec (x := level) (y := 1#u32) (by scalar_tac)) parentHeight_is
      simpa using sum_is
    obtain ⟨parentIndex, _, returned⟩ := first_part returned
    obtain ⟨parent, _, returned⟩ := first_part returned
    obtain ⟨nodeIndex, _, returned⟩ := first_part returned
    obtain ⟨side, _, returned⟩ := first_part returned
    obtain ⟨⟨left, right⟩, _, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨nextNode, nextHashes⟩, node_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair, Result.ok.injEq] at returned
    subst returned
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [parentHeight_value, Nat.succ_mul]
    exact counted.and_then (node_hash_counted node_is)
  · rename_i not_below
    have all : level.val = 9 := by
      have : ¬ level.val < params.SPHX_XMSS_HEIGHT.val := not_below
      omega
    rw [Result.ok.injEq] at returned
    subst returned
    rwa [all] at counted

/-- **`fxmss_root_from_leaf` counts one node for each level of its path.** -/
theorem fxmss_root_counted {hashes : tweakable.TweakableHash} {leafKey : Array Std.U8 16#usize} {leaf : trees.FxmssLeaf}
    {path : Slice Std.U8} {levels : Nat} (path_length : path.length = 16 * levels)
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : trees.fxmss_root_from_leaf hashes leafKey leaf path = ok answer) :
    Counted hashes.hashing answer.2.hashing (levels * nodeBlocks) := by
  have hash_bytes := hash_size
  unfold trees.fxmss_root_from_leaf trees.fxmss_root_from_leaf_loop at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨nodeCount, nodeCount_is, returned⟩ := first_part returned
  have count_value : nodeCount.val = levels := by
    have nodeCount_value := kept (Usize.div_spec (Slice.len path) (by omega)) nodeCount_is
    rw [nodeCount_value, hash_bytes, Slice.len_val, path_length]
    exact Nat.mul_div_cancel_left levels (by omega)
  refine loop_kept
    (fun current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U64 × Std.U8 × Std.Usize =>
      current.2.2.2.2.val ≤ levels ∧ Counted hashes.hashing current.1.hashing (current.2.2.2.2.val * nodeBlocks))
    (fun last => Counted hashes.hashing last.2.hashing (levels * nodeBlocks)) ?_
    ⟨by simp, by simpa using counted_nothing hashes.hashing⟩ returned
  rintro ⟨currentHashes, node, ancestorIndex, parentHeight, level⟩ next ⟨level_low, counted⟩ returned
  unfold trees.fxmss_root_from_leaf_loop.body at returned
  dsimp only at level_low counted returned
  split at returned
  · rename_i below
    have inside : level.val < nodeCount.val := below
    simp only [lift, bind_ok] at returned
    obtain ⟨firstByte, _, returned⟩ := first_part returned
    obtain ⟨sibling, _, returned⟩ := first_part returned
    obtain ⟨parentIndex, _, returned⟩ := first_part returned
    obtain ⟨parent, _, returned⟩ := first_part returned
    obtain ⟨side, _, returned⟩ := first_part returned
    obtain ⟨⟨left, right⟩, _, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨nextNode, nextHashes⟩, node_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨nextLevel, nextLevel_is, returned⟩ := first_part returned
    have nextLevel_value : nextLevel.val = level.val + 1 := by
      have sum_is := kept (Usize.add_spec (x := level) (y := 1#usize) (by scalar_tac)) nextLevel_is
      simpa using sum_is
    rw [Result.ok.injEq] at returned
    subst returned
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [nextLevel_value, Nat.succ_mul]
    exact counted.and_then (node_hash_counted node_is)
  · rename_i not_below
    have all : level.val = levels := by
      have : ¬ level.val < nodeCount.val := not_below
      omega
    rw [Result.ok.injEq] at returned
    subst returned
    rwa [all] at counted

/-- The thirteen levels that the ten trees of FORS climb together. -/
theorem fors_climb_counted {hashes : tweakable.TweakableHash} {treeSignatures : Slice Std.U8}
    {leafIndexes : Array Std.U32 10#usize} {tree : address.AddressPrefix} {keypairIndex : Std.U32}
    {blocks : Array (Array Std.U8 64#usize) 10#usize} {nodes : Array (Array Std.U8 16#usize) 10#usize}
    {answer : tweakable.TweakableHash × Array (Array Std.U8 16#usize) 10#usize}
    (returned : trees.climb_fors_trees_loop1 hashes treeSignatures leafIndexes tree keypairIndex blocks nodes 0#u32
      = ok answer) :
    Counted hashes.hashing answer.1.hashing (13 * 10) := by
  have height := fors_height
  unfold trees.climb_fors_trees_loop1 at returned
  refine loop_kept
    (fun current : tweakable.TweakableHash × Array (Array Std.U8 64#usize) 10#usize
        × Array (Array Std.U8 16#usize) 10#usize × Std.U32 =>
      current.2.2.2.val ≤ 13 ∧ Counted hashes.hashing current.1.hashing (current.2.2.2.val * 10))
    (fun last => Counted hashes.hashing last.1.hashing (13 * 10)) ?_
    ⟨by simp, by simpa using counted_nothing hashes.hashing⟩ returned
  rintro ⟨currentHashes, currentBlocks, currentNodes, level⟩ next ⟨level_low, counted⟩ returned
  unfold trees.climb_fors_trees_loop1.body at returned
  dsimp only at level_low counted returned
  split at returned
  · rename_i below
    have inside : level.val < 13 := by
      have : level.val < params.SPHX_FORS_HEIGHT.val := below
      omega
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair] at returned
    obtain ⟨parentBlocks, _, returned⟩ := first_part returned
    obtain ⟨⟨nextHashes, outputs⟩, hashed_is, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨nextLevel, nextLevel_is, returned⟩ := first_part returned
    have nextLevel_value : nextLevel.val = level.val + 1 := by
      have sum_is := kept (U32.add_spec (x := level) (y := 1#u32) (by scalar_tac)) nextLevel_is
      simpa using sum_is
    rw [Result.ok.injEq] at returned
    subst returned
    have one_level := hash_blocks_counted hashed_is
    rw [to_slice_length] at one_level
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [nextLevel_value, Nat.succ_mul]
    exact counted.and_then one_level
  · rename_i not_below
    have all : level.val = 13 := by
      have : ¬ level.val < params.SPHX_FORS_HEIGHT.val := not_below
      omega
    rw [Result.ok.injEq] at returned
    subst returned
    rwa [all] at counted

/-- **`fors_public_key_from_signature` counts the ten trees and their roots.** -/
theorem fors_counted {hashes : tweakable.TweakableHash} {signature : trees.ForsSignature}
    {messageDigest : Array Std.U8 17#usize} {tree : address.AddressPrefix} {keypairIndex : Std.U32}
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : trees.fors_public_key_from_signature hashes signature messageDigest tree keypairIndex = ok answer) :
    Counted hashes.hashing answer.2.hashing forsBlocks := by
  rcases KeySteps.fors_steps hashes signature messageDigest tree keypairIndex
    with steps_are | ⟨_, key, after, _, given, ⟨_, counted⟩, _⟩
  swap
  · rw [given, Result.ok.injEq] at returned
    rwa [← returned]
  rw [steps_are] at returned
  obtain ⟨leafIndexes, _, returned⟩ := first_part returned
  unfold trees.climb_fors_trees at returned
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair] at returned
  obtain ⟨leafBlocks, _, returned⟩ := first_part returned
  obtain ⟨⟨hashes1, leaves⟩, leaves_are, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨hashes2, roots⟩, roots_are, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨rootsAddress, _, returned⟩ := first_part returned
  obtain ⟨joined, _, returned⟩ := first_part returned
  have leaves_counted := hash_blocks_counted leaves_are
  have key_counted := compress_values_counted returned
  rw [to_slice_length] at leaves_counted key_counted
  exact (leaves_counted.and_then (fors_climb_counted roots_are)).and_then key_counted

/-! ## The hypertree -/

/-- One layer: a one-time signature and nine nodes. -/
theorem layer_counted {layers : Slice Std.U8} {hashes : tweakable.TweakableHash} {message : Array Std.U8 16#usize}
    {treeIndex : Std.U64} {leafIndex : Std.U32} {layer : Std.U8} (inside : layer.val < 5)
    {following : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U64 × Std.U32 × Std.U8}
    (returned : verify.hypertree_root_loop.body layers hashes message treeIndex leafIndex layer
      = ok (ControlFlow.cont following)) :
    Counted hashes.hashing following.1.hashing (layerBlocks (byteValues message.val)) := by
  have below : layer < params.SPHX_LAYER_COUNT := by
    have := layer_count
    change layer.val < params.SPHX_LAYER_COUNT.val
    omega
  unfold verify.hypertree_root_loop.body at returned
  rw [ite_eq_left below] at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨layerSize, _, returned⟩ := first_part returned
  obtain ⟨firstByte, _, returned⟩ := first_part returned
  obtain ⟨chainsSize, _, returned⟩ := first_part returned
  obtain ⟨pathOffset, _, returned⟩ := first_part returned
  obtain ⟨chainBytes, _, returned⟩ := first_part returned
  obtain ⟨chainValues, _, returned⟩ := first_part returned
  obtain ⟨layerEnd, _, returned⟩ := first_part returned
  obtain ⟨pathBytes, _, returned⟩ := first_part returned
  obtain ⟨path, _, returned⟩ := first_part returned
  obtain ⟨⟨leafKey, hashes1⟩, leafKey_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨root, hashes2⟩, root_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨nextLeaf, _, returned⟩ := first_part returned
  obtain ⟨nextTree, _, returned⟩ := first_part returned
  obtain ⟨nextLayer, _, returned⟩ := first_part returned
  simp only [Result.ok.injEq, ControlFlow.cont.injEq] at returned
  subst returned
  have counted := (wots_tw_counted leafKey_is).and_then (xmss_root_counted root_is)
  have one : valueBlocks = 1 := by decide
  rwa [layerBlocks, one, Nat.mul_one]

/-- **`hypertree_root` counts its five layers**, each of which signs the root of the one below. -/
theorem hypertree_root_counted {hashes : tweakable.TweakableHash} {layers : Slice Std.U8}
    {forsPublicKey : Array Std.U8 16#usize} {treeIndex : Std.U64} {leafIndex : Std.U32} {pkSeed : List Nat}
    (seeded : Seeded hashes pkSeed) (layers_length : layers.length = 3520)
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : verify.hypertree_root hashes layers forsPublicKey treeIndex leafIndex = ok answer) :
    Counted hashes.hashing answer.2.hashing (hypertreeBlocks (byteValues layers.val) pkSeed 5 0
      (byteValues forsPublicKey.val) treeIndex.val leafIndex.val) := by
  have layer_total := layer_count
  unfold verify.hypertree_root verify.hypertree_root_loop at returned
  set total := hypertreeBlocks (byteValues layers.val) pkSeed 5 0 (byteValues forsPublicKey.val) treeIndex.val
    leafIndex.val with total_is
  refine loop_kept
    (fun current : tweakable.TweakableHash × Array Std.U8 16#usize × Std.U64 × Std.U32 × Std.U8 =>
      current.2.2.2.2.val ≤ 5 ∧ Seeded current.1 pkSeed ∧
        ∃ before, Counted hashes.hashing current.1.hashing before ∧
          before + hypertreeBlocks (byteValues layers.val) pkSeed (5 - current.2.2.2.2.val) current.2.2.2.2.val
            (byteValues current.2.1.val) current.2.2.1.val current.2.2.2.1.val = total)
    (fun last => Counted hashes.hashing last.2.hashing total) ?_
    ⟨by simp, seeded, 0, counted_nothing hashes.hashing, by rw [total_is, Nat.zero_add]; rfl⟩ returned
  rintro ⟨currentHashes, message, currentTree, currentLeaf, layer⟩ next
    ⟨layer_low, current_seeded, before, counted, rest⟩ returned
  dsimp only at layer_low current_seeded counted rest returned
  by_cases inside : layer.val < 5
  · obtain ⟨following, rfl, next_seeded, root_is, nextTree_is, nextLeaf_is, nextLayer_is⟩ :=
      kept (Hypertree.layer_spec currentHashes layers message currentTree currentLeaf layer pkSeed current_seeded
        layers_length inside) returned
    dsimp only
    refine ⟨by omega, next_seeded, _, counted.and_then (layer_counted inside returned), ?_⟩
    rw [← rest, show 5 - layer.val = (5 - following.2.2.2.2.val) + 1 by omega, root_is, nextTree_is, nextLeaf_is,
      nextLayer_is, Nat.add_assoc]
    rfl
  · have all : layer.val = 5 := by omega
    unfold verify.hypertree_root_loop.body at returned
    rw [ite_eq_right (by
      change ¬ layer.val < params.SPHX_LAYER_COUNT.val
      omega), Result.ok.injEq] at returned
    subst returned
    rw [all] at rest
    dsimp only
    rwa [← rest]

end ShrincsProofs.Rust.SignatureCounts
