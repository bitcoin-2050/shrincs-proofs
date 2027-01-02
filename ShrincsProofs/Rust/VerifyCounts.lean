/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The blocks counted for each path of the verification (`src/verify.rs`), as Aeneas translated it, from the digest of the
message to the last root.
-/
import ShrincsProofs.Rust.SignatureCounts
import ShrincsProofs.Rust.StatelessSignature
import ShrincsProofs.Rust.Verify

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.Copies
open ShrincsProofs.Rust.EngineCounts ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.MessageDigest
open ShrincsProofs.Rust.Returned ShrincsProofs.Rust.Signature ShrincsProofs.Rust.SignatureCounts
open ShrincsProofs.Rust.StatelessDigest ShrincsProofs.Rust.StatelessSignature ShrincsProofs.Rust.StreamCounts
open ShrincsProofs.Rust.TweakableHashes

namespace ShrincsProofs.Rust.VerifyCounts

open bitcoin2050_shrincs

/-- **`verify_stateful` counts what the path with state costs**, when it accepts. -/
theorem verify_stateful_counted {hashes : tweakable.TweakableHash} {view : signature.StatefulSignature}
    {bound : message_digest.BoundMessage} {key : verify.PublicKey}
    (path_length : view.authentication_path.length = 16 * (255 - view.leaf.height.val))
    {after : tweakable.TweakableHash} (returned : verify.verify_stateful hashes view bound key = ok (none, after)) :
    Counted hashes.hashing after.hashing
      (statefulBlocks (255 - view.leaf.height.val) (boundValues bound).length) := by
  unfold verify.verify_stateful tweakable.TweakableHash.impl.hashing at returned
  obtain ⟨position, _, returned⟩ := first_part returned
  simp only [bind_ok, uncurry_apply_pair] at returned
  obtain ⟨⟨digest, hashing1⟩, digest_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have digest_counted := stateful_message_digest_counted digest_is
  obtain ⟨⟨root, hashes2⟩, root_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  cases root with
  | Err refusal => simp at returned
  | Ok value =>
    have after_is : hashes2 = after := by
      obtain ⟨same, _, returned⟩ := first_part returned
      split at returned
      · simpa using returned
      · simp at returned
    subst after_is
    unfold verify.stateful_root_from_signature at root_is
    simp only [lift, bind_ok] at root_is
    obtain ⟨⟨leafKey, hashes3⟩, leafKey_is, root_is⟩ := first_part root_is
    simp only [uncurry_apply_pair] at root_is
    cases leafKey with
    | Err refusal => simp at root_is
    | Ok leafKey =>
      dsimp only at root_is
      obtain ⟨⟨climbed, hashes4⟩, climbed_is, root_is⟩ := first_part root_is
      simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at root_is
      obtain ⟨_, rfl⟩ := root_is
      have counted := (digest_counted.and_then (wots_c_counted leafKey_is)).and_then
        (fxmss_root_counted path_length climbed_is)
      have chain_steps : (wotsCChains * chainLastIndex - wotsCConstantSum) * valueBlocks = 240 := by decide
      rw [statefulBlocks, chain_steps, show wotsCChains * 16 = 512 from rfl]
      simpa only [Nat.add_assoc] using counted

/-- **`verify_stateless` counts what the path without state costs**, whatever it answers. -/
theorem verify_stateless_counted {hashes : tweakable.TweakableHash} {view : signature.StatelessSignature}
    {bound : message_digest.BoundMessage} {key : verify.PublicKey} {bytes : List Nat}
    (seeded : Seeded hashes (byteValues key.public_seed.val)) (cut : CutAsSlhDsa bytes view)
    (allowed : 48 + (boundValues bound).length < 2 ^ 61)
    {answer : Option verify.VerifyError × tweakable.TweakableHash}
    (returned : verify.verify_stateless hashes view bound key = ok answer) :
    Counted hashes.hashing answer.2.hashing (statelessBlocks (boundValues bound) (bytes.drop 1)
      (byteValues key.public_seed.val) (byteValues key.stateless_root.val)) := by
  obtain ⟨randomizer_is, forsBytes_are, forsBytes_length, layers_are, layers_length⟩ := cut
  unfold verify.verify_stateless tweakable.TweakableHash.impl.hashing at returned
  simp only [bind_ok, uncurry_apply_pair] at returned
  obtain ⟨⟨digest, hashing1⟩, digest_returned, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have digest_is := kept (stateless_message_digest_spec hashes.hashing _ bound allowed) digest_returned
  dsimp only at digest_is
  rw [randomizer_is] at digest_is
  obtain ⟨fields, fields_are, returned⟩ := first_part returned
  obtain ⟨forsDigest_is, treeIndex_is, leafIndex_is⟩ := kept (split_stateless_digest_spec digest) fields_are
  obtain ⟨⟨forsKey, hashes2⟩, forsKey_returned, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨forsKey_is, seeded2⟩ := kept (Fors.fors_public_key_from_signature_spec { hashes with hashing := hashing1 }
    view.fors_trees fields.fors_digest _ fields.leaf_index _ seeded forsBytes_length) forsKey_returned
  dsimp only at forsKey_is seeded2
  obtain ⟨⟨root, hashes3⟩, root_returned, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have after_is : hashes3 = answer.2 := by
    obtain ⟨same, _, returned⟩ := first_part returned
    split at returned <;>
    · rw [Result.ok.injEq] at returned
      rw [← returned]
  have counted := ((stateless_message_digest_counted digest_returned).and_then (fors_counted forsKey_returned)).and_then
    (hypertree_root_counted seeded2 layers_length root_returned)
  have first_layer : (0#u8 : Std.U8).val = 0 := rfl
  rw [layers_are, forsKey_is, forsBytes_are, forsDigest_is, treeIndex_is, leafIndex_is, digest_is,
    first_layer] at counted
  rw [← after_is, statelessBlocks]
  simp only [slice_after_first]
  exact counted

/-! ## The counter of 64 bits is wide enough -/

theorem layerBlocks_low (message : List Nat) : layerBlocks message ≤ 544 := by
  have index_low : ∀ index ∈ wotsTwMessageToIndexes message, index ≤ 15 := by
    intro index member
    obtain ⟨chain, inside, rfl⟩ := List.mem_iff_getElem.mp member
    have := Checksums.message_index_le message chain
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] at this
  have chain_total : (wotsTwMessageToIndexes message).length = 35 := by
    simp [wotsTwMessageToIndexes, base2b, wotsTwMessageChains, wotsTwChecksumChains]
  have steps_are := (stepsLeft_of_sum _ index_low).1
  rw [chain_total] at steps_are
  have one : valueBlocks = 1 := by decide
  have rest : tweakableBlocks ((wotsTwMessageChains + wotsTwChecksumChains) * 16) + xmssTreeHeight * nodeBlocks
      = 19 := by decide
  rw [layerBlocks, Nat.add_assoc, rest, one]
  omega

theorem hypertreeBlocks_low (signature pkSeed : List Nat) (count layer : Nat) (message : List Nat)
    (treeIndex leafIndex : Nat) :
    hypertreeBlocks signature pkSeed count layer message treeIndex leafIndex ≤ 544 * count := by
  induction count generalizing layer message treeIndex leafIndex with
  | zero => simp [hypertreeBlocks]
  | succ count induction_hypothesis =>
    have here := layerBlocks_low message
    have above := induction_hypothesis (layer + 1)
      (xmssPublicKeyFromSignature leafIndex
        (slice signature (layer * xmssSignatureSize) ((layer + 1) * xmssSignatureSize)) message pkSeed layer treeIndex)
      (treeIndex / 2 ^ xmssTreeHeight) (treeIndex % 2 ^ xmssTreeHeight)
    rw [hypertreeBlocks]
    dsimp only
    omega

theorem statefulBlocks_low (leafDepth boundLength : Nat) (depth_low : leafDepth ≤ 255) (short : boundLength < 2 ^ 61) :
    seedBlock + statefulBlocks leafDepth boundLength < 2 ^ 64 := by
  have digest : statefulDigestBlocks boundLength = (57 + boundLength + 72) / 64 + 2 := rfl
  have fixed : grindBlocks + (wotsCChains * chainLastIndex - wotsCConstantSum) * valueBlocks
      + tweakableBlocks (wotsCChains * 16) = 250 := by decide
  have node : nodeBlocks = 1 := by decide
  rw [statefulBlocks, digest, node, seedBlock]
  omega

theorem statelessBlocks_low (boundMessage signature pkSeed slRoot : List Nat) (short : boundMessage.length < 2 ^ 61) :
    seedBlock + statelessBlocks boundMessage signature pkSeed slRoot < 2 ^ 64 := by
  have digest : statelessDigestBlocks boundMessage.length = (48 + boundMessage.length + 72) / 64 + 2 := rfl
  have fors : forsBlocks = 143 := by decide
  rw [statelessBlocks, digest, fors, seedBlock]
  dsimp only
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (hypertreeBlocks_low _ _ _ _ _ _ _) _) _) ?_
  rw [hypertreeLayers]
  omega

/-! ## The number told -/

/-- From an engine that has counted nothing, the number told is the number of blocks. -/
theorem told_exactly {start seeded after : engine.HashEngine} {blocks : Nat} (from_zero : start.compressions.val = 0)
    (seed : Counted start seeded seedBlock) (rest : Counted seeded after blocks) (low : seedBlock + blocks < 2 ^ 64) :
    after.compressions.val = seedBlock + blocks := by
  have all := seed.and_then rest
  rw [Counted, from_zero, Nat.zero_add] at all
  rw [all]
  exact Nat.mod_eq_of_lt low

/-- A signature accepted is told with the count of the engine. -/
theorem verdict_told {kind : verify.SignatureKind} {refusal : Option verify.VerifyError}
    {hashes : tweakable.TweakableHash} {verified : verify.Verified}
    (returned : verify.verdict kind refusal hashes = ok (core.result.Result.Ok verified)) :
    refusal = none ∧ verified.compressions = hashes.hashing.compressions := by
  unfold verify.verdict tweakable.TweakableHash.compressions engine.HashEngine.impl.compressions at returned
  cases refusal with
  | none =>
    simp only [bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at returned
    exact ⟨rfl, by rw [← returned]⟩
  | some cause => simp at returned

end ShrincsProofs.Rust.VerifyCounts
