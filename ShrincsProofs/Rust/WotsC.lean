/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key that a WOTS+C signature gives (`src/wots.rs`), as Aeneas translated it: `wots_c_pubkey_from_sig` of
the BIP, refusals included.
-/
import ShrincsProofs.Rust.EngineKeys
import ShrincsProofs.Rust.HashValues
import ShrincsProofs.Rust.Checksums

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Chains
open ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.Returned ShrincsProofs.Rust.WholeKeys

namespace ShrincsProofs.Rust.WotsC

open bitcoin2050_shrincs

/-! ## The steps left to each chain -/

theorem saturating_sub_value (minuend subtrahend : Std.U8) :
    (core.num.U8.saturating_sub minuend subtrahend).val = minuend.val - subtrahend.val := by
  have small : minuend.val - subtrahend.val < 2 ^ 8 := by scalar_tac
  simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val, Nat.max_eq_right (Nat.zero_le _)]
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt small

theorem remaining_steps_spec {CHAINS : Std.Usize} (starts : Array Std.U8 CHAINS) (lastIndex : Std.U8)
    (small : ∀ chain, (byteValues starts.val).getD chain 0 ≤ lastIndex.val) :
    wots.remaining_steps starts lastIndex ⦃ result =>
      ∀ chain, chain < CHAINS.val →
        (byteValues result.val).getD chain 0 = lastIndex.val - (byteValues starts.val).getD chain 0 ⦄ := by
  unfold wots.remaining_steps wots.remaining_steps_loop
  apply loop.spec_decr_nat (fun current => CHAINS.val - current.2.val)
    (fun current => current.2.val ≤ CHAINS.val ∧ ∀ chain, chain < current.2.val →
      (byteValues current.1.val).getD chain 0 = lastIndex.val - (byteValues starts.val).getD chain 0)
  · rintro ⟨current, chain⟩ ⟨chain_low, written⟩
    unfold wots.remaining_steps_loop.body
    dsimp only at chain_low written ⊢
    split
    · rename_i below
      have inside : chain.val < CHAINS.val := below
      obtain ⟨start, start_is, start_read⟩ := element_read starts chain inside
      have start_value : (byteValues starts.val).getD chain.val 0 = start.val := by
        rw [byteValues, List.getD_eq_getElem?_getD, List.getElem?_map, start_read]
        rfl
      have start_small := small chain.val
      simp only [start_is, bind_ok, lift]
      have left_is := saturating_sub_value lastIndex start
      set left := core.num.U8.saturating_sub lastIndex start
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Array.update_spec current chain left
        (by simpa using inside))
      simp only [updated_is, bind_ok]
      step as ⟨ next, next_is ⟩
      refine ⟨by omega, fun other other_below => ?_, by omega⟩
      have inside_list : chain.val < (byteValues current.val).length := by rw [byteValues_length]; simpa using inside
      have updated_values : byteValues updated.val = (byteValues current.val).set chain.val left.val := by
        rw [updated_value, Array.set_val_eq, byteValues, List.map_set]
        rfl
      rw [updated_values, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases here : chain.val = other
      · subst here
        rw [ite_eq_left rfl, ite_eq_left inside_list, start_value]
        simp only [Option.getD_some]
        omega
      · rw [ite_eq_right here, ← List.getD_eq_getElem?_getD]
        exact written other (by omega)
    · rename_i not_below
      have all : chain.val = CHAINS.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← all]
      exact written
  · exact ⟨by simp, fun chain below => absurd below (by simp)⟩

/-- The walk of a verification: one key, whose chains go from their start to their end. -/
theorem one_key_of_starts {CHAINS : Std.Usize} {starts stepCounts : Array Std.U8 CHAINS} (keyAddress : address.Address)
    (chainsPerKey : Std.Usize) (few_chains : CHAINS.val ≤ 256) (enough : CHAINS.val ≤ chainsPerKey.val)
    (start_low : ∀ chain, (byteValues starts.val).getD chain 0 ≤ 15)
    (stepCounts_are : ∀ chain, chain < CHAINS.val →
      (byteValues stepCounts.val).getD chain 0 = 15 - (byteValues starts.val).getD chain 0) :
    OneKey {
      key_addresses := Array.to_slice (Array.make 1#usize [keyAddress])
      chains_per_key := chainsPerKey
      start_indexes := Array.to_slice starts
      step_counts := Array.to_slice stepCounts
      secrecy := chains.Secrecy.Public } keyAddress CHAINS.val := by
  refine ⟨by simp [Array.to_slice], enough, by simp [Array.to_slice], by simp [Array.to_slice], few_chains,
    fun chain inside => ?_⟩
  have low := start_low chain
  have left := stepCounts_are chain inside
  simp only [startOf, stepsOf, to_slice_values]
  omega

/-! ## The public key of a signature -/

/-- The bytes of a WOTS+C signature: its counter, then its chain values. -/
def wotsCSignatureBytes (signature : wots.WotsCSignature) : List Nat :=
  bigEndian 2 signature.counter.val ++ byteValues signature.chain_values.val

theorem counter_of_signature (signature : wots.WotsCSignature) :
    fromBytes (slice (wotsCSignatureBytes signature) 0 2) = signature.counter.val := by
  have small : signature.counter.val < 65536 := by scalar_tac
  rw [slice, wotsCSignatureBytes, List.drop_zero, List.take_left' (bigEndian_length 2 _), fromBytes_bigEndian]
  exact Nat.mod_eq_of_lt small

theorem value_of_signature (signature : wots.WotsCSignature) (chain : Nat) :
    slice (wotsCSignatureBytes signature) (2 + chain * 16) (2 + (chain + 1) * 16)
      = slice (byteValues signature.chain_values.val) (chain * 16) ((chain + 1) * 16) := by
  have further : (2 + chain * 16) = (bigEndian 2 signature.counter.val).length + chain * 16 := by rw [bigEndian_length]
  rw [slice, slice, show 2 + (chain + 1) * 16 - (2 + chain * 16) = 16 by omega,
    show (chain + 1) * 16 - chain * 16 = 16 by omega, wotsCSignatureBytes, further, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- **`wots_c_public_key_from_signature` is `wots_c_pubkey_from_sig` of the BIP**: the public key it gives, or its
refusal of the counter. -/
theorem wots_c_public_key_from_signature_spec (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
    (messageDigest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) (pkSeed : List Nat)
    (seeded : Seeded hashes pkSeed) :
    wots.wots_c_public_key_from_signature hashes signature messageDigest leaf ⦃ result =>
      Seeded result.2 pkSeed ∧
      (match result.1 with
        | core.result.Result.Ok publicKey => some (byteValues publicKey.val)
        | core.result.Result.Err _ => none)
      = wotsCPublicKeyFromSignature (wotsCSignatureBytes signature) (byteValues messageDigest.val) pkSeed
          leaf.height.val leaf.index.val ⦄ := by
  have chain_count : params.WOTS_C_CHAIN_COUNT.val = 32 := by simp [params.WOTS_C_CHAIN_COUNT]
  have last_index : params.WOTS_C_CHAIN_LAST_INDEX.val = 15 := by simp [params.WOTS_C_CHAIN_LAST_INDEX]
  rcases KeySteps.wots_c_steps hashes signature messageDigest leaf with steps_are |
    ⟨grindAddress, grindHash, hashes1, starts, key, after, address_is, hash_is, starts_are, given, ⟨same_state, _⟩, key_is⟩
  swap
  · have grindAddress_is := kept (wots_c_grind_spec leaf) address_is
    obtain ⟨grindHash_is, seeded1⟩ :=
      kept (grind_hash_spec hashes grindAddress messageDigest signature.counter pkSeed seeded) hash_is
    have found_is := kept (Checksums.wots_c_constant_sum_indexes_spec grindHash) starts_are
    dsimp only at grindHash_is seeded1
    change some (byteValues starts.val) = wotsCConstantSumIndexes (byteValues grindHash.val) at found_is
    rw [grindHash_is, grindAddress_is] at found_is
    have mapped : wotsCMapDigest pkSeed (byteValues messageDigest.val) leaf.height.val leaf.index.val
        (fromBytes (slice (wotsCSignatureBytes signature) 0 2)) = some (byteValues starts.val) := by
      rw [counter_of_signature, wotsCMapDigest, ← found_is]
    rw [given, WP.spec_ok]
    refine ⟨⟨seeded1.1, by rw [same_state]; exact seeded1.2⟩, ?_⟩
    rw [wotsCPublicKeyFromSignature, mapped]
    simp only [Option.map_some, Option.some.injEq]
    rw [key_is, seeded1.2]
    have bytes_length : (byteValues signature.chain_values.val).length = 512 := byteValues_array_length _
    refine (keyOfSignature_seeded pkSeed _ _ seeded.1 (by simp [wotsCHashAddress, packAddress, bigEndian_length]) _ _ _
      (fun chain inside => by rw [slice, List.length_take, List.length_drop, bytes_length]; omega)).trans ?_
    refine congrArg (fun tips => tweakableHash pkSeed _ (List.flatten tips)) (List.map_congr_left fun chain _ => ?_)
    rw [value_of_signature, show 15 = chainLastIndex from rfl, walked_is_wotsCChainIter]
  rw [steps_are]
  unfold KeySteps.cKeySteps
  apply WP.spec_bind (wots_c_grind_spec leaf)
  intro grindAddress grindAddress_is
  apply WP.spec_bind (grind_hash_spec hashes grindAddress messageDigest signature.counter pkSeed seeded)
  rintro ⟨grindHashValue, hashes1⟩ ⟨grindHash_is, seeded1⟩
  simp only [uncurry_apply_pair]
  dsimp only at grindHash_is seeded1
  apply WP.spec_bind (Checksums.wots_c_constant_sum_indexes_spec grindHashValue)
  intro found found_is
  change found.map (fun chainIndexes : Array Std.U8 32#usize => byteValues chainIndexes.val)
    = wotsCConstantSumIndexes (byteValues grindHashValue.val) at found_is
  rw [grindHash_is, grindAddress_is] at found_is
  have mapped : wotsCMapDigest pkSeed (byteValues messageDigest.val) leaf.height.val leaf.index.val
      (fromBytes (slice (wotsCSignatureBytes signature) 0 2))
      = found.map fun chainIndexes : Array Std.U8 32#usize => byteValues chainIndexes.val := by
    rw [counter_of_signature, wotsCMapDigest, found_is]
  rw [wotsCPublicKeyFromSignature, mapped]
  cases found with
  | none =>
    simp only [WP.spec_ok, Option.map_none]
    exact ⟨seeded1, trivial⟩
  | some starts =>
    have start_low : ∀ chain, (byteValues starts.val).getD chain 0 ≤ 15 := by
      rw [Option.map_some, wotsCConstantSumIndexes] at found_is
      dsimp only at found_is
      split at found_is
      · rw [Option.some.injEq] at found_is
        intro chain
        rw [found_is, List.getD_eq_getElem?_getD]
        cases read : (base2b _ chainBits wotsCChains)[chain]? with
        | none => simp
        | some index =>
          have := base2b_lt _ _ _ index (List.mem_of_getElem? read)
          simp only [chainBits] at this
          simp only [Option.getD_some]
          omega
      · cases found_is
    dsimp only
    apply WP.spec_bind (remaining_steps_spec starts params.WOTS_C_CHAIN_LAST_INDEX (by rw [last_index]; exact start_low))
    intro stepCounts stepCounts_are
    rw [last_index] at stepCounts_are
    apply WP.spec_bind (wots_c_hash_spec leaf 0#u32)
    intro keyAddress keyAddress_is
    have keyAddress_value : addressValues keyAddress = wotsCHashAddress leaf.height.val leaf.index.val 0 0 := by
      simpa using keyAddress_is
    simp only [lift, bind_ok]
    apply WP.spec_bind (hash_values_spec 32#usize (Array.to_slice signature.chain_values) (by simp [Array.to_slice]))
    intro firstValues firstValues_are
    rw [to_slice_values] at firstValues_are
    simp only [Array.to_slice_mut, uncurry_apply_pair]
    set walk : chains.ChainWalk := {
      key_addresses := Array.to_slice (Array.make 1#usize [keyAddress])
      chains_per_key := params.WOTS_C_CHAIN_COUNT
      start_indexes := Array.to_slice starts
      step_counts := Array.to_slice stepCounts
      secrecy := chains.Secrecy.Public } with walk_is
    have starts_read : ∀ chain, startOf walk chain = (byteValues starts.val).getD chain 0 := fun chain => by
      simp only [startOf, walk_is, to_slice_values]
    have steps_read : ∀ chain, chain < 32 → stepsOf walk.step_counts chain = 15 - (byteValues starts.val).getD chain 0 :=
      fun chain inside => by
        simp only [stepsOf, walk_is, to_slice_values]
        exact stepCounts_are chain (by simpa using inside)
    have one_key : OneKey walk keyAddress 32 :=
      one_key_of_starts keyAddress params.WOTS_C_CHAIN_COUNT (by simp) (by rw [chain_count]; simp) start_low
        stepCounts_are
    apply WP.spec_bind (walk_public_chains_spec (CAPACITY := 35#usize) walk keyAddress 32 one_key pkSeed
      (Array.to_slice firstValues) (by simp [Array.to_slice]) (by simp) hashes1 seeded1)
    rintro ⟨hashes2, tips⟩ ⟨seeded2, tips_length, tips_are⟩
    simp only [uncurry_apply_pair]
    dsimp only at seeded2 tips_length tips_are
    apply WP.spec_bind (wots_c_public_key_spec leaf)
    intro publicKeyAddress publicKeyAddress_is
    apply WP.spec_bind (joined_values_spec 512#usize _ (by simp))
    intro joined joined_is
    have joined_value : byteValues joined.val = joinedValues tips.val := by
      rw [joined_is, Array.from_slice_val _ _ (by have : tips.val.length = tips.length := rfl; simp; omega)]
    apply WP.spec_bind (compress_values_spec hashes2 publicKeyAddress (Array.to_slice joined) pkSeed seeded2
      (by simp [Array.to_slice]))
    rintro ⟨publicKey, hashes3⟩ ⟨publicKey_is, seeded3⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    dsimp only at publicKey_is seeded3
    refine ⟨seeded3, ?_⟩
    simp only [Option.map_some, Option.some.injEq]
    rw [publicKey_is, publicKeyAddress_is, to_slice_values, joined_value, joinedValues_of_slice, tips_length]
    congr 2
    apply List.map_congr_left
    intro chain member
    have inside : chain < 32 := List.mem_range.mp member
    rw [tips_are chain inside, starts_read, steps_read chain inside, keyAddress_value, value_of_signature, firstValues_are chain inside,
      show 15 = chainLastIndex from rfl, walked_is_wotsCChainIter]

end ShrincsProofs.Rust.WotsC
