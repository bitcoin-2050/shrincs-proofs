/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key of a one-time signature, computed whole in the registers (`KeyFromSignature::run` of
`src/arm_tweakable.rs`), as Aeneas translated it: every chain walks to its last index, and the values reached are hashed
together.
-/
import ShrincsProofs.Rust.ArmCompress
import ShrincsProofs.Rust.ArmWalk
import ShrincsProofs.Rust.ArmWhole
import ShrincsProofs.Rust.Chains

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmSort ShrincsProofs.Rust.ArmWalk ShrincsProofs.Rust.ArmCompress
open ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.WholeKeys
open ShrincsProofs.Rust.Chains ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.ArmWhole ShrincsProofs.Rust.EngineCounts

namespace ShrincsProofs.Rust.ArmKeys

open bitcoin2050_shrincs

/-- The values of a signature, in the registers. -/
theorem load_values_spec (values : Slice (Array Std.U8 16#usize)) (loaded : Slice Arm.Register)
    (same_length : values.length = loaded.length) :
    arm_tweakable.load_values values loaded ⦃ result => result.length = loaded.length ∧
      ∀ chain, chain < loaded.length → registersAt result chain = valueOf values chain ⦄ := by
  have count_is : (core.cmp.impls.OrdUsize.min (Slice.len loaded) (Slice.len values)).val = loaded.length := by
    rw [least_of_two, Slice.len_val, Slice.len_val]; omega
  unfold arm_tweakable.load_values arm_tweakable.load_values_loop
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdUsize.min (Slice.len loaded) (Slice.len values) = count at count_is
  apply WP.spec_mono (every_place_of_slice (fun chain _ register => registerBytes register = valueOf values chain)
    _ _ ?turn ?stop)
  case turn =>
    intro current index before _ current_is start_is
    have inside : index.val < loaded.length := (List.getElem?_eq_some_iff.mp start_is).1
    have below : index < count := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index count (by omega)
    have in_values : index.val < values.val.length := lt_of_lt_of_eq inside same_length.symm
    have there := List.getElem?_eq_getElem in_values
    obtain ⟨register, register_is, register_value⟩ := value_of_spec (load_value_spec values.val[index.val])
    unfold arm_tweakable.load_values_loop.body
    simp only [below, ↓reduceIte, slice_read _ _ _ there, register_is, bind_ok, slice_write _ _ _ _ current_is, next_is,
      WP.spec_ok]
    refine ⟨_, _, rfl, next_value, ?_⟩
    rw [register_value, valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, there]
    rfl
  case stop =>
    intro current index _ past
    have not_below : ¬ index < count := by scalar_tac
    unfold arm_tweakable.load_values_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro result ⟨result_length, result_are⟩
  refine ⟨result_length, fun chain chain_low => ?_⟩
  obtain ⟨value, value_is, good⟩ := result_are chain _ (List.getElem?_eq_getElem chain_low)
  rw [registersAt, value_is, ← good]
  rfl

/-- How many steps each chain has to make. -/
theorem steps_to_the_ends_spec (indexes : Slice Std.U8) (few : indexes.length ≤ 35)
    (low : ∀ chain, chain < indexes.length → byteIn indexes.val chain ≤ 15) :
    arm_tweakable.steps_to_the_ends indexes ⦃ counts => ∀ chain, chain < indexes.length →
      stepsIn (Array.to_slice counts) chain = 15 - byteIn indexes.val chain ⦄ := by
  have most : arm_tweakable.MAX_CHAINS.val = 35 := by simp [arm_tweakable.MAX_CHAINS, params.WOTS_TW_CHAIN_COUNT]
  have last : arm_tweakable.LAST_INDEX.val = 15 := by simp [arm_tweakable.LAST_INDEX]
  have count_is : (core.cmp.impls.OrdUsize.min (Slice.len indexes) arm_tweakable.MAX_CHAINS).val = indexes.length := by
    rw [least_of_two, Slice.len_val, most]; omega
  unfold arm_tweakable.steps_to_the_ends arm_tweakable.steps_to_the_ends_loop
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdUsize.min (Slice.len indexes) arm_tweakable.MAX_CHAINS = count at count_is
  apply loop.spec_decr_nat (fun current => count.val - current.2.val) (fun current => current.2.val ≤ count.val ∧
    ∀ chain, chain < current.2.val → byteIn current.1.val chain = 15 - byteIn indexes.val chain)
  · rintro ⟨counts, chain⟩ ⟨inside, done⟩
    dsimp only at inside done ⊢
    unfold arm_tweakable.steps_to_the_ends_loop.body
    by_cases below : chain < count
    · have chain_low : chain.val < indexes.length := by scalar_tac
      obtain ⟨index, index_is, index_value⟩ := byteIn_there indexes.val chain.val chain_low
      obtain ⟨next, next_is, next_value⟩ := next_index chain count (by scalar_tac)
      have there := List.getElem?_eq_getElem (l := counts.val) (i := chain.val) (by simp; omega)
      simp only [below, ↓reduceIte, slice_read _ _ _ index_is, lift, bind_ok, array_write _ _ _ _ there, next_is,
        WP.spec_ok]
      refine ⟨⟨by scalar_tac, fun other other_low => ?_⟩, by scalar_tac⟩
      rw [Aeneas.Std.Array.set_val_eq, byteIn_set _ _ _ _ (by simp; omega)]
      split
      · rename_i same
        rw [same, ← index_value]
        rw [← last]
        simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val, Nat.max_eq_right (Nat.zero_le _)]
        exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (by have := arm_tweakable.LAST_INDEX.bv.isLt; omega))
      · exact done other (by omega)
    · simp only [below, ↓reduceIte, WP.spec_ok]
      intro chain' chain_low
      have small := low chain' chain_low
      rw [stepsIn, Array.to_slice, Slice.from_val]
      rw [done chain' (by scalar_tac)]
      omega
  · exact ⟨Nat.zero_le _, fun chain chain_low => absurd chain_low (Nat.not_lt_zero _)⟩

/-- The registers of a list of values, one after the other. -/
theorem registers_in_order (values : Slice Arm.Register) (wanted : Nat → List Nat)
    (are : ∀ chain, chain < values.length → registersAt values chain = wanted chain) :
    values.val.flatMap registerBytes = (List.range values.length).flatMap wanted := by
  have all : values.val.map registerBytes = (List.range values.length).map wanted := by
    apply List.ext_getElem (by simp)
    intro place first second
    have inside : place < values.length := by simpa using first
    have here := are place inside
    rw [registersAt, List.getElem?_eq_getElem inside] at here
    simpa using here
  rw [List.flatMap_def, all, ← List.flatMap_def]

/-- **The public key of a signature**, and its compressions: one for each step of a chain, then those of the last hash. -/
theorem key_run_spec (asked : whole_constructions.KeyFromSignature) (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (chains : Nat) (few : chains ≤ 35)
    (values_length : asked.values.length = chains) (indexes_length : asked.indexes.length = chains)
    (low : ∀ chain, chain < chains → byteIn asked.indexes.val chain ≤ 15)
    (no_chain : ((addressValues asked.chains).drop 14).take 2 = [0, 0]) :
    arm_tweakable.KeyFromSignature.run asked self ⦃ result =>
      result.1.val = ((List.range chains).map fun chain => 15 - byteIn asked.indexes.val chain).sum
        + (22 + 16 * chains + 9 + 63) / 64 ∧
      ∃ output, result.2 = { asked with output } ∧ byteValues output.val
        = keyOfSignature start (addressValues asked.chains) (addressValues asked.public_key) chains
          (byteIn asked.indexes.val) (valueOf asked.values) ⦄ := by
  have most : arm_tweakable.MAX_CHAINS.val = 35 := by simp [arm_tweakable.MAX_CHAINS, params.WOTS_TW_CHAIN_COUNT]
  have count_is : (core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len asked.values)
      (Slice.len asked.indexes)) arm_tweakable.MAX_CHAINS).val = chains := by
    rw [least_of_two, least_of_two, Slice.len_val, Slice.len_val, most]; omega
  unfold arm_tweakable.KeyFromSignature.run
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len asked.values)
      (Slice.len asked.indexes)) arm_tweakable.MAX_CHAINS = count at count_is
  obtain ⟨zero, zero_is⟩ : ∃ zero, arm_vectors.zero = ok zero := ⟨_, rfl⟩
  simp only [zero_is, bind_ok]
  apply WP.spec_bind (first_elements_lent (Array.repeat 35#usize zero) count (by simp; omega))
  rintro ⟨empty, _⟩ ⟨empty_length, _⟩
  rw [count_is] at empty_length
  dsimp only at empty_length
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (load_values_spec asked.values empty (by omega))
  rintro loaded ⟨loaded_length, loaded_are⟩
  rw [empty_length] at loaded_length loaded_are
  apply WP.spec_bind (steps_to_the_ends_spec asked.indexes (by omega) (by rw [indexes_length]; exact low))
  intro counts counts_are
  rw [indexes_length] at counts_are
  apply WP.spec_bind (walk_run_spec
    ⟨asked.chains, asked.indexes, Array.to_slice counts⟩ self start start_is loaded (by omega) (by simp only; omega)
    (by rw [loaded_length]; simp; omega) no_chain)
  rintro ⟨steps, tips⟩ ⟨steps_are, tips_length, tips_are⟩
  dsimp only at steps_are tips_length tips_are
  rw [loaded_length] at steps_are tips_length tips_are
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (compress_values_spec self start start_is asked.public_key tips (by omega))
  rintro _ ⟨output, rfl, output_is⟩
  obtain ⟨stored, stored_is, stored_value⟩ := value_of_spec (store_value_spec output)
  obtain ⟨blocks, blocks_is, blocks_value⟩ := value_of_spec (blocks_of_values_spec count (by omega))
  have sum_is : ((List.range chains).map (stepsIn (Array.to_slice counts))).sum
      = ((List.range chains).map fun chain => 15 - byteIn asked.indexes.val chain).sum :=
    congrArg List.sum (List.map_congr_left fun chain chain_in => counts_are chain (List.mem_range.mp chain_in))
  have sum_small : ((List.range chains).map fun chain => 15 - byteIn asked.indexes.val chain).sum ≤ chains * 15 := by
    have each := List.sum_le_length_nsmul ((List.range chains).map fun chain => 15 - byteIn asked.indexes.val chain) 15
      (by simp)
    simpa using each
  simp only [one_read, bind_ok, stored_is, blocks_is]
  step as ⟨ total, total_is ⟩
  refine ⟨by rw [total_is, steps_are, sum_is, blocks_value, count_is], stored, rfl, ?_⟩
  rw [stored_value, output_is, keyOfSignature, registers_in_order tips _ (fun chain chain_low => tips_are chain (tips_length ▸ chain_low)),
    tips_length]
  refine congrArg (fun values => messageHash start (addressValues asked.public_key ++ values)) ?_
  refine congrArg List.flatten (List.map_congr_left fun chain chain_in => ?_)
  have chain_low := List.mem_range.mp chain_in
  rw [loaded_are chain chain_low, counts_are chain chain_low]

/-- **The key of a signature, asked of the engine.** -/
theorem whole_key_gives (hashes : tweakable.TweakableHash) (chainsAddress keyAddress : address.Address)
    (indexes : Slice Std.U8) (values : Slice (Array Std.U8 16#usize)) (chains : Nat) (few : chains ≤ 35)
    (values_length : values.length = chains) (indexes_length : indexes.length = chains)
    (low : ∀ chain, chain < chains → byteIn indexes.val chain ≤ 15)
    (no_chain : ((addressValues chainsAddress).drop 14).take 2 = [0, 0]) :
    whole_constructions.TweakableHash.whole_key_from_signature hashes (Array.make 2#usize [chainsAddress, keyAddress])
      indexes values = ok (none, hashes) ∨
    ∃ key after, whole_constructions.TweakableHash.whole_key_from_signature hashes
        (Array.make 2#usize [chainsAddress, keyAddress]) indexes values = ok (some key, after) ∧
      after.seeded_state = hashes.seeded_state ∧
      Counted hashes.hashing after.hashing (((List.range chains).map fun chain => 15 - byteIn indexes.val chain).sum
        + (22 + 16 * chains + 9 + 63) / 64) ∧
      byteValues key.val = keyOfSignature (hashWordsOf hashes.seeded_state) (addressValues chainsAddress)
        (addressValues keyAddress) chains (byteIn indexes.val) (valueOf values) := by
  obtain ⟨start, start_is, start_hash⟩ := value_of_spec (start_load_spec hashes.seeded_state)
  let asked : whole_constructions.KeyFromSignature :=
    { chains := chainsAddress, public_key := keyAddress, indexes, values, output := Array.repeat 16#usize 0#u8 }
  obtain ⟨⟨compressions, built⟩, run_is, count_is, key, built_is, key_is⟩ := value_of_spec
    (key_run_spec asked start _ start_hash chains few values_length indexes_length low no_chain)
  dsimp only at built_is count_is key_is
  subst built_is
  have given := constructs_gives hashes (whole_constructions.Construction.KeyFromSignature asked)
    (whole_constructions.Construction.KeyFromSignature { asked with output := key }) compressions (by
      unfold arm_tweakable.run
      simp only [start_is, bind_ok, run_is, uncurry_apply_pair])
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

end ShrincsProofs.Rust.ArmKeys
