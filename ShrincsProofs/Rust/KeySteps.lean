/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key of a one-time signature, step by step, as the crate computes it with the portable engine. In some
builds the crate first asks its engine to do this work whole, and an engine may accept or not. So four statements say
what the crate does in every build: it runs the steps, or its engine gives the whole value, for every seed, and counts
its compressions. `EngineKeys.lean` proves them for the build that is read.
-/
import ShrincsProofs.Spec.Compressions
import ShrincsProofs.Rust.Chunks
import ShrincsProofs.Rust.EngineCounts
import ShrincsProofs.Rust.WholeForests
import ShrincsProofs.Rust.WholeTrees

open Aeneas Aeneas.Std Result ControlFlow Error
open bitcoin2050_shrincs
open ShrincsProofs.Spec ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Chains
open ShrincsProofs.Rust.EngineCounts ShrincsProofs.Rust.WholeKeys ShrincsProofs.Rust.WholeTrees ShrincsProofs.Rust.WholeForests

namespace ShrincsProofs.Rust.KeySteps

/-- The steps of `wots_tw_public_key_from_signature`. -/
def twKeySteps
  (hashes : tweakable.TweakableHash)
  (chain_values : Array (Array Std.U8 16#usize) 35#usize)
  (message : Array Std.U8 16#usize) (key_pair : wots.WotsTwKeyPair) :
  Result ((Array Std.U8 16#usize) × tweakable.TweakableHash)
  := do
  let start_indexes ← indexes.wots_tw_message_to_indexes message
  let step_counts ←
    wots.remaining_steps start_indexes params.WOTS_TW_CHAIN_LAST_INDEX
  let a ←
    address.Address.wots_tw_hash key_pair.tree key_pair.keypair_index 0#u32
  let s ← lift (Array.to_slice (Array.make 1#usize [ a ]))
  let s1 ← lift (Array.to_slice start_indexes)
  let s2 ← lift (Array.to_slice step_counts)
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut chain_values)
  let (hashes1, s4) ←
    chains.walk_public_chains 35#usize hashes
      {
        key_addresses := s,
        chains_per_key := params.WOTS_TW_CHAIN_COUNT,
        start_indexes := s1,
        step_counts := s2,
        secrecy := chains.Secrecy.Public
      } s3
  let public_key_address ←
    address.Address.wots_tw_public_key key_pair.tree key_pair.keypair_index
  let chain_values1 := to_slice_mut_back s4
  let tips ← hash_values.joined_values 560#usize chain_values1
  let s5 ← lift (Array.to_slice tips)
  tweakable.TweakableHash.compress_values hashes1 public_key_address s5

/-- The steps of `wots_c_public_key_from_signature`. -/
def cKeySteps
  (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
  (message_digest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) :
  Result ((core.result.Result (Array Std.U8 16#usize) wots.CounterRejected) ×
    tweakable.TweakableHash)
  := do
  let grind_address ← address.Address.wots_c_grind leaf
  let (grind_hash, hashes1) ←
    tweakable.TweakableHash.grind_hash hashes grind_address message_digest
      signature.counter
  let o ← indexes.wots_c_constant_sum_indexes grind_hash
  match o with
  | none =>
    ok (core.result.Result.Err { counter := signature.counter }, hashes1)
  | some start_indexes =>
    let step_counts ←
      wots.remaining_steps start_indexes params.WOTS_C_CHAIN_LAST_INDEX
    let a ← address.Address.wots_c_hash leaf 0#u32
    let s ← lift (Array.to_slice (Array.make 1#usize [ a ]))
    let s1 ← lift (Array.to_slice start_indexes)
    let s2 ← lift (Array.to_slice step_counts)
    let s3 ← lift (Array.to_slice signature.chain_values)
    let chain_tips ← hash_values.hash_values 32#usize s3
    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut chain_tips)
    let (hashes2, s5) ←
      chains.walk_public_chains 35#usize hashes1
        {
          key_addresses := s,
          chains_per_key := params.WOTS_C_CHAIN_COUNT,
          start_indexes := s1,
          step_counts := s2,
          secrecy := chains.Secrecy.Public
        } s4
    let public_key_address ← address.Address.wots_c_public_key leaf
    let chain_tips1 := to_slice_mut_back s5
    let tips ← hash_values.joined_values 512#usize chain_tips1
    let s6 ← lift (Array.to_slice tips)
    let (a1, hashes3) ←
      tweakable.TweakableHash.compress_values hashes2 public_key_address s6
    ok (core.result.Result.Ok a1, hashes3)

/-! ## The steps, or the whole value from the engine -/

/-- What an engine leaves after a whole value: the same seed, and its compressions counted. -/
def DoneWhole (before after : tweakable.TweakableHash) (compressions : Nat) : Prop :=
  after.seeded_state = before.seeded_state ∧ Counted before.hashing after.hashing compressions

/-- `wots_tw_public_key_from_signature` runs its steps, or gives the whole key. -/
def TwKeyGiven (hashes : tweakable.TweakableHash) (chainValues : Array (Array Std.U8 16#usize) 35#usize)
    (message : Array Std.U8 16#usize) (keyPair : wots.WotsTwKeyPair) : Prop :=
  wots.wots_tw_public_key_from_signature hashes chainValues message keyPair
    = twKeySteps hashes chainValues message keyPair ∨
  ∃ key after, wots.wots_tw_public_key_from_signature hashes chainValues message keyPair = ok (key, after) ∧
    DoneWhole hashes after (stepsLeft (wotsTwMessageToIndexes (byteValues message.val)) + tweakableBlocks 560) ∧
    byteValues key.val = keyOfSignature (hashWordsOf hashes.seeded_state)
      (wotsTwHashAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val 0 0)
      (wotsTwPublicKeyAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val) 35
      (fun chain => (wotsTwMessageToIndexes (byteValues message.val)).getD chain 0)
      (valueOf (Array.to_slice chainValues))

/-- `wots_c_public_key_from_signature` runs its steps, or hashes the counter, finds its indexes and gives the whole
key. -/
def CKeyGiven (hashes : tweakable.TweakableHash) (signature : wots.WotsCSignature)
    (messageDigest : Array Std.U8 32#usize) (leaf : address.AddressPrefix) : Prop :=
  wots.wots_c_public_key_from_signature hashes signature messageDigest leaf
    = cKeySteps hashes signature messageDigest leaf ∨
  ∃ grindAddress grindHash hashes1 starts key after,
    address.Address.wots_c_grind leaf = ok grindAddress ∧
    tweakable.TweakableHash.grind_hash hashes grindAddress messageDigest signature.counter
      = ok (grindHash, hashes1) ∧
    indexes.wots_c_constant_sum_indexes grindHash = ok (some starts) ∧
    wots.wots_c_public_key_from_signature hashes signature messageDigest leaf
      = ok (core.result.Result.Ok key, after) ∧
    DoneWhole hashes1 after (stepsLeft (byteValues starts.val) + tweakableBlocks 512) ∧
    byteValues key.val = keyOfSignature (hashWordsOf hashes1.seeded_state)
      (wotsCHashAddress leaf.height.val leaf.index.val 0 0) (wotsCPublicKeyAddress leaf.height.val leaf.index.val) 32
      (fun chain => (byteValues starts.val).getD chain 0)
      (fun chain => slice (byteValues signature.chain_values.val) (chain * 16) ((chain + 1) * 16))

/-- `xmss_root_from_leaf` runs its loop, or gives the root of the whole climb. -/
def XmssRootGiven (hashes : tweakable.TweakableHash) (leaf : Array Std.U8 16#usize) (keypairIndex : Std.U32)
    (tree : address.AddressPrefix) (authenticationPath : Array (Array Std.U8 16#usize) 9#usize) : Prop :=
  trees.xmss_root_from_leaf hashes leaf keypairIndex tree authenticationPath
    = trees.xmss_root_from_leaf_loop hashes keypairIndex tree authenticationPath leaf 0#u32 ∨
  ∃ root after, trees.xmss_root_from_leaf hashes leaf keypairIndex tree authenticationPath = ok (root, after) ∧
    DoneWhole hashes after (9 * nodeBlocks) ∧
    byteValues root.val = climbedNode (hashWordsOf hashes.seeded_state)
      ((xmssTreeAddress tree.height.val tree.index.val 0 0).take 16) keypairIndex.val (Array.to_slice authenticationPath)
      (byteValues leaf.val) 9

/-- `fors_public_key_from_signature` climbs its trees, or gives the whole key of the forest. -/
def ForsKeyGiven (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (messageDigest : Array Std.U8 17#usize) (tree : address.AddressPrefix) (keypairIndex : Std.U32) : Prop :=
  trees.fors_public_key_from_signature hashes signature messageDigest tree keypairIndex = (do
      let leafIndexes ← trees.fors_leaf_indexes messageDigest
      trees.climb_fors_trees hashes signature.bytes leafIndexes tree keypairIndex) ∨
  ∃ leafIndexes key after, trees.fors_leaf_indexes messageDigest = ok leafIndexes ∧
    trees.fors_public_key_from_signature hashes signature messageDigest tree keypairIndex = ok (key, after) ∧
    DoneWhole hashes after forsBlocks ∧
    byteValues key.val = keyOfForest (hashWordsOf hashes.seeded_state)
      (forsTreeAddress tree.height.val tree.index.val keypairIndex.val 0 0)
      (forsRootsAddress tree.height.val tree.index.val keypairIndex.val)
      (fun number => (leafIndexes.val.map (·.val)).getD number 0)
      (fun number height => slice (slice (byteValues signature.bytes.val) (number * 224) ((number + 1) * 224))
        (16 * height) (16 * height + 16))

/-- The steps of each chain up to its last index, added, are the steps that the indexes leave. -/
theorem steps_of_each_chain (indexes : List Nat) :
    ((List.range indexes.length).map fun chain => 15 - indexes.getD chain 0).sum = stepsLeft indexes := by
  rw [stepsLeft]
  congr 1
  apply List.ext_getElem
  · simp
  · intro chain inside _
    have here : chain < indexes.length := by simpa using inside
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem here,
      Option.getD_some]
    rfl

/-- The hash of a counter gives an answer from every state, with a seed or not. -/
theorem grind_hash_returns (hashes : tweakable.TweakableHash) (tweak : address.Address) (digest : Array Std.U8 32#usize)
    (counter : Std.U16) : ∃ value after,
      tweakable.TweakableHash.grind_hash hashes tweak digest counter = ok (value, after) := by
  obtain ⟨block, block_is, _⟩ := value_of_spec (TweakableHashes.grind_block_spec tweak digest counter)
  obtain ⟨⟨value, hashing⟩, value_is, _⟩ := value_of_spec
    (TweakableHashes.hash_block_from_state_spec hashes.hashing hashes.seeded_state block)
  unfold tweakable.TweakableHash.grind_hash tweakable.TweakableHash.hash_one_block
  simp only [block_is, value_is, bind_ok, uncurry_apply_pair]
  exact ⟨_, _, rfl⟩

/-- The values of a signature cut into arrays of 16 bytes, read in its bytes. -/
theorem value_of_chunks (bytes : Slice Std.U8) (chain : Nat) (inside : chain < bytes.val.length / 16) :
    valueOf (wholeChunks 16#usize bytes) chain = slice (byteValues bytes.val) (chain * 16) ((chain + 1) * 16) := by
  have there := List.getElem?_eq_getElem (l := (wholeChunks 16#usize bytes).val) (i := chain)
    (by rw [Chunks.wholeChunks_length]; exact inside)
  have chunk_is := Chunks.wholeChunks_get 16#usize bytes chain _ there
  rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map, there, Option.map_some, Option.getD_some,
    TweakableHashes.outputValues,
    chunk_is, slice, byteValues, byteValues, List.map_take, List.map_drop]
  congr 1
  · simp
    omega
  · rw [show (16#usize : Std.Usize).val * chain = chain * 16 by simp; omega]

/-- The values of a forest cut into trees of fourteen arrays of 16 bytes, read in its bytes. -/
theorem value_of_trees (bytes : Slice Std.U8) (number height : Nat) (inside : number < bytes.val.length / 16 / 14)
    (low : height < 14) :
    ((((wholeChunks 14#usize (wholeChunks 16#usize bytes)).val[number]?).bind fun values =>
        values.val[height]?).map fun value => byteValues value.val).getD []
      = slice (slice (byteValues bytes.val) (number * 224) ((number + 1) * 224)) (16 * height) (16 * height + 16) := by
  have there := List.getElem?_eq_getElem (l := (wholeChunks 14#usize (wholeChunks 16#usize bytes)).val)
    (i := number) (by rw [Chunks.wholeChunks_length, Chunks.wholeChunks_length]; exact inside)
  have tree_is := Chunks.wholeChunks_get 14#usize _ number _ there
  have here := value_of_chunks bytes (14 * number + height) (by omega)
  rw [valueOf, List.getD_eq_getElem?_getD, List.getElem?_map] at here
  rw [there, Option.bind_some, tree_is, List.getElem?_take_of_lt (by simpa using low), List.getElem?_drop]
  refine Eq.trans here ?_
  rw [slice, slice, slice, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  · omega
  · congr 1
    omega

end ShrincsProofs.Rust.KeySteps
