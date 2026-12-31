/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key that a WOTS-TW signature gives (`src/wots.rs`), as Aeneas translated it: `wots_tw_pubkey_from_sig` of
the BIP, which is Algorithm 8 of FIPS 205.
-/
import ShrincsProofs.Spec.Stateless
import ShrincsProofs.Rust.StatelessAddresses
import ShrincsProofs.Rust.WotsC

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Chains
open ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.StatelessAddresses

namespace ShrincsProofs.Rust.WotsTw

open bitcoin2050_shrincs

/-! ## The chains of the BIP -/

theorem stepAddress_of_wots_tw (layer treeAddress keypairIndex chain step : Nat) :
    stepAddress (wotsTwHashAddress layer treeAddress keypairIndex 0 0) chain step
      = wotsTwHashAddress layer treeAddress keypairIndex chain step := by
  have cut : wotsTwHashAddress layer treeAddress keypairIndex 0 0
      = (bigEndian 1 layer ++ bigEndian 8 treeAddress ++ bigEndian 1 0 ++ bigEndian 4 keypairIndex)
        ++ (bigEndian 4 0 ++ bigEndian 4 0) := by
    simp [wotsTwHashAddress, packAddress]
  rw [stepAddress, cut, List.take_left' (by simp [bigEndian_length])]
  rfl

/-- The chain of the BIP, from `start` to `stop`. -/
theorem walked_is_wotsTwChainIter (pkSeed value : List Nat) (layer treeAddress keypairIndex chain start stop : Nat) :
    walked pkSeed (wotsTwHashAddress layer treeAddress keypairIndex 0 0) chain start value (stop - start)
      = wotsTwChainIter value start stop pkSeed layer treeAddress keypairIndex chain := by
  simp only [walked, stepAddress_of_wots_tw, wotsTwChainIter]

/-! ## The indexes of a message -/

/-- An index of the message map never passes the end of its chain, the checksum included. -/
theorem message_index_le (message : List Nat) (chain : Nat) : (wotsTwMessageToIndexes message).getD chain 0 ≤ 15 := by
  have all_small : ∀ index ∈ wotsTwMessageToIndexes message, index < 2 ^ 4 := by
    intro index member
    rw [wotsTwMessageToIndexes, List.mem_append, List.mem_map] at member
    rcases member with of_the_message | ⟨shiftIndex, _, of_the_checksum⟩
    · exact base2b_lt _ _ _ index of_the_message
    · rw [← of_the_checksum]
      exact Nat.mod_lt _ (by norm_num)
  rw [List.getD_eq_getElem?_getD]
  cases read : (wotsTwMessageToIndexes message)[chain]? with
  | none => simp
  | some index =>
    have := all_small index (List.mem_of_getElem? read)
    simp only [Option.getD_some]
    omega

/-! ## The public key of a signature -/

/-- **`wots_tw_public_key_from_signature` is `wots_tw_pubkey_from_sig` of the BIP.** -/
theorem wots_tw_public_key_from_signature_spec (hashes : tweakable.TweakableHash)
    (chainValues : Array (Array Std.U8 16#usize) 35#usize) (message : Array Std.U8 16#usize)
    (keyPair : wots.WotsTwKeyPair) (signature pkSeed : List Nat) (seeded : Seeded hashes pkSeed)
    (values_are : ∀ chain, chain < 35 → valueOf (Array.to_slice chainValues) chain
      = slice signature (chain * 16) ((chain + 1) * 16)) :
    wots.wots_tw_public_key_from_signature hashes chainValues message keyPair ⦃ result =>
      byteValues result.1.val = wotsTwPublicKeyFromSignature signature (byteValues message.val) pkSeed
        keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val ∧
      Seeded result.2 pkSeed ⦄ := by
  have chain_count : params.WOTS_TW_CHAIN_COUNT.val = 35 := by simp [params.WOTS_TW_CHAIN_COUNT]
  have last_index : params.WOTS_TW_CHAIN_LAST_INDEX.val = 15 := by simp [params.WOTS_TW_CHAIN_LAST_INDEX]
  unfold wots.wots_tw_public_key_from_signature
  apply WP.spec_bind (Checksums.wots_tw_message_to_indexes_spec message)
  intro starts starts_are
  change byteValues starts.val = wotsTwMessageToIndexes (byteValues message.val) at starts_are
  have start_low : ∀ chain, (byteValues starts.val).getD chain 0 ≤ 15 := fun chain => by
    rw [starts_are]
    exact message_index_le _ chain
  apply WP.spec_bind (WotsC.remaining_steps_spec starts params.WOTS_TW_CHAIN_LAST_INDEX
    (by rw [last_index]; exact start_low))
  intro stepCounts stepCounts_are
  rw [last_index] at stepCounts_are
  apply WP.spec_bind (wots_tw_hash_spec keyPair.tree keyPair.keypair_index 0#u32)
  intro keyAddress keyAddress_is
  have keyAddress_value : addressValues keyAddress = wotsTwHashAddress keyPair.tree.height.val keyPair.tree.index.val
      keyPair.keypair_index.val 0 0 := by simpa using keyAddress_is
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  set walk : chains.ChainWalk := {
    key_addresses := Array.to_slice (Array.make 1#usize [keyAddress])
    chains_per_key := params.WOTS_TW_CHAIN_COUNT
    start_indexes := Array.to_slice starts
    step_counts := Array.to_slice stepCounts
    secrecy := chains.Secrecy.Public } with walk_is
  have starts_read : ∀ chain, startOf walk chain = (byteValues starts.val).getD chain 0 := fun chain => by
    simp only [startOf, walk_is, to_slice_values]
  have steps_read : ∀ chain, chain < 35 → stepsOf walk.step_counts chain = 15 - (byteValues starts.val).getD chain 0 :=
    fun chain inside => by
      simp only [stepsOf, walk_is, to_slice_values]
      exact stepCounts_are chain (by simpa using inside)
  have one_key : OneKey walk keyAddress 35 := by
    refine ⟨by simp [walk_is, Array.to_slice], ?_, by simp [walk_is, Array.to_slice],
      by simp [walk_is, Array.to_slice], by omega, fun chain inside => ?_⟩
    · simp only [walk_is, chain_count]
      omega
    · have := start_low chain
      rw [starts_read, steps_read chain inside]
      omega
  apply WP.spec_bind (walk_public_chains_spec (CAPACITY := 35#usize) walk keyAddress 35 one_key pkSeed
    (Array.to_slice chainValues) (by simp [Array.to_slice]) (by simp) hashes seeded)
  rintro ⟨hashes1, tips⟩ ⟨seeded1, tips_length, tips_are⟩
  simp only [uncurry_apply_pair]
  dsimp only at seeded1 tips_length tips_are
  apply WP.spec_bind (wots_tw_public_key_spec keyPair.tree keyPair.keypair_index)
  intro publicKeyAddress publicKeyAddress_is
  apply WP.spec_bind (joined_values_spec 560#usize _ (by simp))
  intro joined joined_is
  have joined_value : byteValues joined.val = joinedValues tips.val := by
    rw [joined_is, Array.from_slice_val _ _ (by have : tips.val.length = tips.length := rfl; simp; omega)]
  apply WP.spec_mono (compress_values_spec hashes1 publicKeyAddress (Array.to_slice joined) pkSeed seeded1
    (by simp [Array.to_slice]))
  rintro ⟨publicKey, hashes2⟩ ⟨publicKey_is, seeded2⟩
  dsimp only at publicKey_is seeded2 ⊢
  refine ⟨?_, seeded2⟩
  rw [publicKey_is, publicKeyAddress_is, to_slice_values, joined_value, joinedValues_of_slice, tips_length,
    wotsTwPublicKeyFromSignature]
  congr 2
  apply List.map_congr_left
  intro chain member
  have inside : chain < 35 := List.mem_range.mp member
  rw [tips_are chain inside, starts_read, steps_read chain inside, keyAddress_value, values_are chain inside, starts_are,
    show 15 = chainLastIndex from rfl, walked_is_wotsTwChainIter]

end ShrincsProofs.Rust.WotsTw
