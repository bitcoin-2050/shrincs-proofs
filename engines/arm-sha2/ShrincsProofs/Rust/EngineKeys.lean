/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the crate does when it asks its engine for a whole value, in the build for 64-bit Arm processors with the feature
`arm-sha2`: the portable engine does nothing whole, and the crate runs its steps; the SHA-2 instructions give the whole
value, and count its compressions.
-/
import ShrincsProofs.Rust.ArmFors
import ShrincsProofs.Rust.Checksums
import ShrincsProofs.Rust.ForsIndexes
import ShrincsProofs.Rust.KeySteps

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.StatelessAddresses ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Chains
open ShrincsProofs.Rust.ArmSort ShrincsProofs.Rust.ArmWhole ShrincsProofs.Rust.ArmKeys ShrincsProofs.Rust.ArmFors
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.WholeKeys ShrincsProofs.Rust.WholeForests
open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.KeySteps

/-- Every chain address of a key has the number 0 before the engine writes the number of a chain. -/
theorem no_chain_yet (height index addressType keypairIndex : Nat) :
    ((packAddress height index addressType keypairIndex 0 0).drop 14).take 2 = [0, 0] := by
  simp [packAddress, Sha256.bigEndian, List.range_succ]

theorem wots_tw_steps (hashes : tweakable.TweakableHash) (chainValues : Array (Array Std.U8 16#usize) 35#usize)
    (message : Array Std.U8 16#usize) (keyPair : wots.WotsTwKeyPair) :
    TwKeyGiven hashes chainValues message keyPair := by
  obtain ⟨starts, starts_is, starts_are⟩ := value_of_spec (Checksums.wots_tw_message_to_indexes_spec message)
  change byteValues starts.val = wotsTwMessageToIndexes (byteValues message.val) at starts_are
  obtain ⟨keyAddress, keyAddress_is, keyAddress_value⟩ :=
    value_of_spec (wots_tw_hash_spec keyPair.tree keyPair.keypair_index 0#u32)
  obtain ⟨publicKeyAddress, publicKeyAddress_is, publicKeyAddress_value⟩ :=
    value_of_spec (wots_tw_public_key_spec keyPair.tree keyPair.keypair_index)
  have low (chain : Nat) : byteIn (Array.to_slice starts).val chain ≤ 15 := by
    rw [byteIn, to_slice_values, starts_are]
    exact Checksums.message_index_le _ chain
  have given := whole_key_gives hashes keyAddress publicKeyAddress (Array.to_slice starts) (Array.to_slice chainValues)
    35 (by omega) (by simp) (by simp) (fun chain _ => low chain) (by rw [keyAddress_value]; exact no_chain_yet _ _ _ _)
  rcases given with nothing | ⟨key, after, done, same_state, counted, key_is⟩
  · left
    unfold wots.wots_tw_public_key_from_signature twKeySteps
    simp only [starts_is, keyAddress_is, publicKeyAddress_is, nothing, lift, bind_ok, uncurry_apply_pair]
  · right
    refine ⟨key, after, ?_, ⟨same_state, ?_⟩, ?_⟩
    · unfold wots.wots_tw_public_key_from_signature
      simp only [starts_is, keyAddress_is, publicKeyAddress_is, done, lift, bind_ok, uncurry_apply_pair]
    · have starts_length : (byteValues starts.val).length = 35 := by rw [byteValues_length]; simp
      have steps := steps_of_each_chain (byteValues starts.val)
      rw [starts_length, starts_are] at steps
      rw [← steps]
      simp only [byteIn, to_slice_values, starts_are] at counted
      exact counted
    · rw [key_is, keyAddress_value, publicKeyAddress_value]
      refine keyOfSignature_same _ _ _ _ _ _ _ _ (fun chain _ => ?_) fun _ _ => rfl
      rw [byteIn, to_slice_values, starts_are]

theorem wots_c_steps (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
    (messageDigest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) :
    CKeyGiven hashes signature messageDigest leaf := by
  obtain ⟨grindAddress, grindAddress_is, _⟩ := value_of_spec (wots_c_grind_spec leaf)
  obtain ⟨keyAddress, keyAddress_is, keyAddress_value⟩ := value_of_spec (wots_c_hash_spec leaf 0#u32)
  obtain ⟨publicKeyAddress, publicKeyAddress_is, publicKeyAddress_value⟩ := value_of_spec (wots_c_public_key_spec leaf)
  obtain ⟨grindHash, hashes1, hash_is⟩ := grind_hash_returns hashes grindAddress messageDigest signature.counter
  obtain ⟨found, found_is, found_value⟩ := value_of_spec (Checksums.wots_c_constant_sum_indexes_spec grindHash)
  cases found with
  | none =>
    left
    unfold wots.wots_c_public_key_from_signature cKeySteps
    simp only [grindAddress_is, hash_is, found_is, bind_ok, uncurry_apply_pair]
  | some starts =>
    change some (byteValues starts.val) = wotsCConstantSumIndexes (byteValues grindHash.val) at found_value
    have all_low := (Checksums.constant_sum_indexes found_value).1
    have starts_length : (byteValues starts.val).length = 32 := by rw [byteValues_length]; simp
    have low (chain : Nat) (inside : chain < 32) : byteIn (Array.to_slice starts).val chain ≤ 15 := by
      rw [byteIn, to_slice_values, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact all_low _ (List.getElem_mem _)
    have bytes_length : (Array.to_slice signature.chain_values).val.length = 512 := by simp [Array.to_slice]
    have values_length : (wholeChunks 16#usize (Array.to_slice signature.chain_values)).length = 32 := by
      rw [Slice.length, wholeChunks_length, bytes_length]
      rfl
    have given := whole_key_gives hashes1 keyAddress publicKeyAddress (Array.to_slice starts)
      (wholeChunks 16#usize (Array.to_slice signature.chain_values)) 32 (by omega) values_length (by simp) low
      (by rw [keyAddress_value]; exact no_chain_yet _ _ _ _)
    rcases given with nothing | ⟨key, after, done, same_state, counted, key_is⟩
    · left
      unfold wots.wots_c_public_key_from_signature cKeySteps
      simp only [grindAddress_is, hash_is, found_is, keyAddress_is, publicKeyAddress_is, nothing, lift, bind_ok,
        as_chunks_is 16#usize _ (by simp), uncurry_apply_pair]
    · right
      refine ⟨grindAddress, grindHash, hashes1, starts, key, after, grindAddress_is, hash_is, found_is, ?_,
        ⟨same_state, ?_⟩, ?_⟩
      · unfold wots.wots_c_public_key_from_signature
        simp only [grindAddress_is, hash_is, found_is, keyAddress_is, publicKeyAddress_is, done, lift, bind_ok,
          as_chunks_is 16#usize _ (by simp), uncurry_apply_pair]
      · have steps := steps_of_each_chain (byteValues starts.val)
        rw [starts_length] at steps
        rw [← steps]
        simp only [byteIn, to_slice_values] at counted
        exact counted
      · rw [key_is, keyAddress_value, publicKeyAddress_value]
        refine keyOfSignature_same _ _ _ _ _ _ _ _ (fun chain _ => ?_) fun chain inside => ?_
        · rw [byteIn, to_slice_values]
        · rw [value_of_chunks _ _ (by rw [bytes_length]; exact inside), to_slice_values]

theorem xmss_steps (hashes : tweakable.TweakableHash) (leaf : Array Std.U8 16#usize) (keypairIndex : Std.U32)
    (tree : address.AddressPrefix) (authenticationPath : Array (Array Std.U8 16#usize) 9#usize) :
    XmssRootGiven hashes leaf keypairIndex tree authenticationPath := by
  obtain ⟨nodesAddress, nodesAddress_is, nodesAddress_value⟩ := value_of_spec (xmss_tree_spec tree 0#u32 0#u32)
  have path_length : (Array.to_slice authenticationPath).length = 9 := by simp
  have given := whole_climb_gives hashes nodesAddress keypairIndex leaf (Array.to_slice authenticationPath) (by omega)
  rw [path_length, nodesAddress_value] at given
  rcases given with nothing | ⟨root, after, done, same_state, counted, root_is⟩
  · left
    unfold trees.xmss_root_from_leaf
    simp only [nodesAddress_is, nothing, lift, bind_ok, uncurry_apply_pair]
  · right
    refine ⟨root, after, ?_, ⟨same_state, counted⟩, root_is⟩
    unfold trees.xmss_root_from_leaf
    simp only [nodesAddress_is, done, lift, bind_ok, uncurry_apply_pair]

theorem fors_steps (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (messageDigest : Array Std.U8 17#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32) :
    ForsKeyGiven hashes signature messageDigest tree keypairIndex := by
  obtain ⟨leafIndexes, leafIndexes_is, _⟩ := value_of_spec (Fors.fors_leaf_indexes_spec messageDigest)
  rcases whole_fors_key_gives hashes signature leafIndexes { tree, keypair_index := keypairIndex }
    with nothing | ⟨values, key, after, values_are, done, same_state, counted, key_is⟩
  · left
    unfold trees.fors_public_key_from_signature
    simp only [leafIndexes_is, nothing, bind_ok, uncurry_apply_pair]
  · right
    refine ⟨leafIndexes, key, after, leafIndexes_is, ?_, ⟨same_state, counted⟩, ?_⟩
    · unfold trees.fors_public_key_from_signature
      simp only [leafIndexes_is, done, bind_ok, uncurry_apply_pair]
    · have ten : signature.bytes.val.length / 16 / 14 = 10 := by
        have counts := congrArg List.length values_are
        rw [wholeChunks_length, wholeChunks_length] at counts
        simpa using counts.symm
      rw [key_is]
      refine keyOfForest_same _ _ _ _ _ _ fun number height inside low => ?_
      rw [treeValue, values_are]
      exact value_of_trees signature.bytes number height (by omega) low

end ShrincsProofs.Rust.KeySteps
