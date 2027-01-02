/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The verification of every signature (`src/verify.rs`), as Aeneas translated it: the path without state, then both
paths joined. The crate accepts exactly what `shrincs_verify` of BIP 363 accepts, whatever the bytes, and tells how many
blocks SHA-256 compressed.
-/
import ShrincsProofs.Rust.StatelessSignature
import ShrincsProofs.Rust.Verify
import ShrincsProofs.Rust.VerifyCounts

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.MessageDigest
open ShrincsProofs.Rust.Signature ShrincsProofs.Rust.StatelessDigest ShrincsProofs.Rust.StatelessSignature
open ShrincsProofs.Rust.Returned ShrincsProofs.Rust.StreamCounts ShrincsProofs.Rust.Verify
open ShrincsProofs.Rust.VerifyCounts

namespace ShrincsProofs.Rust.VerifyEvery

open bitcoin2050_shrincs

/-! ## A signature without state -/

/-- What `slh_dsa_verify` of the BIP checks once the length is right: the root that the signature leads to is that of
the key. The places count the indicator byte. -/
def LeadsToTheStatelessRoot (bytes boundMessage pkSeed slRoot : List Nat) : Prop :=
  let digest := statelessMessageDigest (slice bytes 1 17) pkSeed slRoot boundMessage
  let treeIndex := fromBytes (slice digest 17 22) % 2 ^ 36
  let leafIndex := fromBytes (slice digest 22 24) % 2 ^ 9
  let forsPublicKey := forsPublicKeyFromSignature (slice bytes 17 2257) (slice digest 0 17) pkSeed 0 treeIndex leafIndex
  hypertreeRoot (slice bytes 2257 5777) pkSeed 5 0 forsPublicKey treeIndex leafIndex = slRoot

theorem verify_stateless_spec (hashes : tweakable.TweakableHash) (view : signature.StatelessSignature)
    (bound : message_digest.BoundMessage) (key : verify.PublicKey) (bytes : List Nat)
    (seeded : Seeded hashes (byteValues key.public_seed.val)) (cut : CutAsSlhDsa bytes view)
    (allowed : 48 + (boundValues bound).length < 2 ^ 61) :
    verify.verify_stateless hashes view bound key ⦃ result =>
      result.1 = none ↔ LeadsToTheStatelessRoot bytes (boundValues bound) (byteValues key.public_seed.val)
        (byteValues key.stateless_root.val) ⦄ := by
  obtain ⟨randomizer_is, forsBytes_are, forsBytes_length, layers_are, layers_length⟩ := cut
  unfold verify.verify_stateless tweakable.TweakableHash.impl.hashing
  simp only [bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (stateless_message_digest_spec hashes.hashing _ bound allowed)
  rintro ⟨digest, hashing1⟩ digest_is
  simp only [uncurry_apply_pair]
  dsimp only at digest_is
  rw [randomizer_is] at digest_is
  apply WP.spec_bind (split_stateless_digest_spec digest)
  rintro fields ⟨forsDigest_is, treeIndex_is, leafIndex_is⟩
  apply WP.spec_bind (Fors.fors_public_key_from_signature_spec { hashes with hashing := hashing1 } view.fors_trees
    fields.fors_digest _ fields.leaf_index _ seeded forsBytes_length)
  rintro ⟨forsKey, hashes2⟩ ⟨forsKey_is, seeded2⟩
  simp only [uncurry_apply_pair]
  dsimp only at forsKey_is seeded2
  apply WP.spec_bind (Hypertree.hypertree_root_spec hashes2 view.layers forsKey fields.tree_index fields.leaf_index _
    seeded2 layers_length)
  rintro ⟨root, hashes3⟩ ⟨root_is, _⟩
  simp only [uncurry_apply_pair]
  dsimp only at root_is
  have first_layer : (0#u8 : Std.U8).val = 0 := rfl
  rw [layers_are, forsKey_is, forsBytes_are, forsDigest_is, treeIndex_is, leafIndex_is, digest_is, first_layer] at root_is
  unfold LeadsToTheStatelessRoot
  dsimp only
  rw [← root_is]
  simp only [same_bytes_spec, bind_ok]
  split
  · rename_i same
    simp only [WP.spec_ok, true_iff]
    exact of_decide_eq_true same
  · rename_i different
    simp only [WP.spec_ok, reduceCtorEq, false_iff]
    exact fun equal => different (decide_eq_true equal)

/-- A signature that starts with 255 is decoded as one without state, or refused. -/
theorem decode_stateless_signature_spec (signatureBytes : Slice Std.U8)
    (stateless : (byteValues signatureBytes.val)[0]? = some 255) :
    signature.decode_signature signatureBytes ⦃ result =>
      match result with
      | core.result.Result.Ok (signature.SignatureView.Stateless view) =>
        signatureBytes.length = 5777 ∧ CutAsSlhDsa (byteValues signatureBytes.val) view
      | core.result.Result.Ok (signature.SignatureView.Stateful _) => False
      | core.result.Result.Err _ => signatureBytes.length ≠ 5777 ⦄ := by
  have bytes_length := byteValues_length signatureBytes.val
  have same_length : signatureBytes.val.length = signatureBytes.length := rfl
  have some_there : 0 < signatureBytes.length := by
    have := (List.getElem?_eq_some_iff.mp stateless).1
    omega
  obtain ⟨indicator, indicator_is, indicator_read⟩ := Chains.byte_read signatureBytes 0#usize some_there
  have indicator_value : indicator.val = 255 := by
    rw [indicator_read, List.getD_eq_getElem?_getD, show (0#usize : Std.Usize).val = 0 from rfl, stateless]
    rfl
  unfold signature.decode_signature core.slice.Slice.is_empty
  simp only [bind_ok]
  split
  · rename_i empty
    have none_there : signatureBytes.length = 0 := by simpa using empty
    omega
  · simp only [indicator_is, bind_ok]
    have same_indicator : indicator = params.FXMSS_HEIGHT := UScalar.eq_of_val_eq (by rw [indicator_value, root_height])
    rw [ite_eq_left same_indicator]
    exact decode_stateless_spec signatureBytes

/-! ## The verification of the BIP -/

/-- `slh_dsa_verify` on what follows the indicator byte. -/
theorem slhDsaVerify_iff (message bytes context pkSeed slRoot sfRoot : List Nat) (some_there : 0 < bytes.length) :
    slhDsaVerify (sfRoot ++ message) (bytes.drop 1) context pkSeed slRoot = true ↔ bytes.length = 5777 ∧
      LeadsToTheStatelessRoot bytes
        (bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ sfRoot ++ message) pkSeed slRoot := by
  unfold slhDsaVerify LeadsToTheStatelessRoot
  simp only [slhDsaSignatureSize, forsSignatureSize, xmssTreeHeight, hypertreeLayers, List.length_drop, slice_after_first,
    List.append_assoc]
  split
  · rename_i wrong_length
    simp only [Bool.false_eq_true, false_iff]
    omega
  · rename_i right_length
    simp only [beq_iff_eq]
    constructor
    · exact fun leads => ⟨by omega, leads⟩
    · exact fun both => both.2

/-- The path without state, once the signature is cut: the verdict is that of the BIP. -/
theorem verdict_without_state_spec (hashes : tweakable.TweakableHash) (view : signature.StatelessSignature)
    (boundContext : message_digest.Context) (key : verify.PublicKey) (context message : Slice Std.U8)
    (bytes : List Nat) (seeded : Seeded hashes (byteValues key.public_seed.val)) (exact_length : bytes.length = 5777)
    (cut : CutAsSlhDsa bytes view) (short : context.length ≤ 255) (same_context : boundContext.bytes = context)
    (length_byte : boundContext.length_byte.val = context.length) (allowed : message.length ≤ 2 ^ 61 - 384) :
    (do
      let bound ← message_digest.BoundMessage.new boundContext key.stateful_root message
      let (refusal, lastHashes) ← verify.verify_stateless hashes view bound key
      verify.verdict verify.SignatureKind.Stateless refusal lastHashes) ⦃ answer =>
        (Accepts answer ↔ slhDsaVerify (byteValues key.stateful_root.val ++ byteValues message.val) (bytes.drop 1)
          (byteValues context.val) (byteValues key.public_seed.val) (byteValues key.stateless_root.val) = true) ∧
        ∀ verified, answer = core.result.Result.Ok verified → verified.kind = verify.SignatureKind.Stateless ⦄ := by
  apply WP.spec_bind (bound_message_spec boundContext _ context message short same_context length_byte allowed)
  rintro bound ⟨bound_is, bound_length⟩
  apply WP.spec_bind (verify_stateless_spec hashes view bound key _ seeded cut (by omega))
  rintro ⟨refusal, lastHashes⟩ refusal_is
  simp only [uncurry_apply_pair]
  dsimp only at refusal_is
  apply WP.spec_mono (verdict_spec _ refusal lastHashes)
  rintro answer ⟨answer_is_verdict, kind_is⟩
  refine ⟨?_, kind_is⟩
  rw [answer_is_verdict, refusal_is, bound_is, slhDsaVerify_iff _ _ _ _ _ _ (by omega)]
  exact ⟨fun leads => ⟨exact_length, leads⟩, fun both => both.2⟩

/-! ## `shrincs_verify` -/

/-- `shrincs_verify` of the BIP, by the first byte of the signature. -/
theorem shrincsVerify_by_first_byte (message bytes context publicKey : List Nat) :
    shrincsVerify message bytes context publicKey
      = if 255 < context.length then false
        else if publicKey.length ≠ 48 then false
        else match bytes[0]? with
          | none => false
          | some indicator =>
            if indicator = 255 then
              slhDsaVerify (slice publicKey 32 48 ++ message) (bytes.drop 1) context (slice publicKey 0 16)
                (slice publicKey 16 32)
            else
              verifyStateful message bytes context (slice publicKey 0 16) (slice publicKey 16 32)
                (slice publicKey 32 48) := by
  unfold shrincsVerify
  cases bytes <;> rfl

/-- The limit of a message is that of the BIP. -/
theorem is_message_too_long_spec (length : Std.U64) :
    params.is_message_too_long length ⦃ is_too_long => is_too_long = true ↔ 2 ^ 61 - 384 < length.val ⦄ := by
  unfold params.is_message_too_long
  apply WP.spec_bind longest_message_spec
  intro longest longest_is
  simp only [WP.spec_ok, decide_eq_true_eq]
  rw [← longest_is]
  exact Iff.rfl

/-- The crate accepts a signature exactly when `shrincs_verify` of BIP 363 does, and says which kind it is: what
`verify_signature_spec` says, apart from the number of compressions. -/
theorem verify_signature_kind (chosenEngine : engine.Sha256Engine)
    (message signatureBytes context publicKey : Slice Std.U8) (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify_with_engine chosenEngine message signatureBytes context publicKey ⦃ answer =>
      (Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true) ∧
      ∀ verified, answer = core.result.Result.Ok verified → KindIs (byteValues signatureBytes.val) verified.kind ⦄ := by
  have context_length : (byteValues context.val).length = context.length := byteValues_length context.val
  have key_length : (byteValues publicKey.val).length = publicKey.length := byteValues_length publicKey.val
  have signature_length : (byteValues signatureBytes.val).length = signatureBytes.length :=
    byteValues_length signatureBytes.val
  have message_length : (UScalar.cast .U64 (Slice.len message)).val = message.length := by
    rw [UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (show message.length < 2 ^ 64 by omega)
  unfold verify.verify_with_engine
  simp only [lift, bind_ok]
  apply WP.spec_bind (is_message_too_long_spec _)
  intro is_too_long is_too_long_is
  split
  · rename_i too_long
    have := is_too_long_is.mp too_long
    omega
  apply WP.spec_bind (context_new_spec context)
  intro checked checked_is
  rw [shrincsVerify_by_first_byte, context_length, key_length]
  cases checked with
  | none =>
    have too_long : 255 < context.length := by
      by_contra short
      rw [ite_eq_left (by omega)] at checked_is
      obtain ⟨_, impossible, _⟩ := checked_is
      cases impossible
    simp only [WP.spec_ok]
    rw [ite_eq_left too_long]
    simp [Accepts]
  | some boundContext =>
    have short : context.length ≤ 255 := by
      by_contra too_long
      rw [ite_eq_right (by omega)] at checked_is
      cases checked_is
    rw [ite_eq_left short] at checked_is
    obtain ⟨_, same_context, context_bytes, length_byte⟩ := checked_is
    cases same_context
    rw [ite_eq_right (by omega)]
    dsimp only
    apply WP.spec_bind (from_bytes_spec publicKey)
    intro read read_is
    cases read with
    | Err refusal =>
      dsimp only at read_is ⊢
      simp only [WP.spec_ok]
      rw [ite_eq_left read_is]
      simp [Accepts]
    | Ok key =>
      dsimp only at read_is ⊢
      obtain ⟨key_size, seed_is, stateless_is, stateful_is⟩ := read_is
      rw [ite_eq_right (by omega), ← seed_is, ← stateless_is, ← stateful_is]
      by_cases stateless : (byteValues signatureBytes.val)[0]? = some 255
      · simp only [stateless, ite_true]
        apply WP.spec_bind (decode_stateless_signature_spec signatureBytes stateless)
        intro decoded decoded_is
        cases decoded with
        | Err cause =>
          have some_there := (List.getElem?_eq_some_iff.mp stateless).1
          dsimp only at decoded_is ⊢
          rw [slhDsaVerify_iff _ _ _ _ _ _ some_there]
          simp [Accepts, signature_length, decoded_is]
        | Ok decoded_view =>
          cases decoded_view with
          | Stateful other => exact absurd decoded_is (by simp)
          | Stateless view =>
            dsimp only at decoded_is ⊢
            obtain ⟨exact_length, cut⟩ := decoded_is
            unfold engine.HashEngine.new
            simp only [bind_ok]
            apply WP.spec_bind (new_spec _ key.public_seed)
            intro hashes seeded
            apply WP.spec_mono (verdict_without_state_spec hashes view boundContext key context message _ seeded
              (by rw [signature_length, exact_length]) cut short context_bytes length_byte allowed)
            rintro answer ⟨accepts, kind_is⟩
            refine ⟨accepts, fun verified told => ?_⟩
            rw [kind_is verified told]
            exact stateless
      · apply WP.spec_bind (decode_signature_spec signatureBytes stateless)
        intro decoded decoded_is
        cases decoded with
        | Err cause =>
          dsimp only at decoded_is ⊢
          simp only [WP.spec_ok]
          cases there : (byteValues signatureBytes.val)[0]? with
          | none => simp [Accepts]
          | some indicator =>
            have not_stateless : ¬ indicator = 255 := fun same => stateless (by rw [there, same])
            dsimp only
            rw [ite_eq_right not_stateless, verifyStateful_iff _ _ _ _ _ _ indicator there]
            simp [Accepts, decoded_is indicator there]
        | Ok decoded_view =>
          cases decoded_view with
          | Stateless other => exact absurd decoded_is (by simp)
          | Stateful view =>
            dsimp only at decoded_is ⊢
            obtain ⟨indicator, there, well_formed, cut⟩ := decoded_is
            have not_stateless : ¬ indicator = 255 := fun same => stateless (by rw [there, same])
            simp only [there, ite_eq_right not_stateless]
            unfold engine.HashEngine.new
            simp only [bind_ok]
            apply WP.spec_bind (new_spec _ key.public_seed)
            intro hashes seeded
            apply WP.spec_mono (verdict_with_state_spec hashes view boundContext key context message _ indicator seeded
              there well_formed cut short context_bytes length_byte allowed)
            rintro answer ⟨accepts, kind_is⟩
            refine ⟨accepts, fun verified told => ?_⟩
            rw [kind_is verified told]
            exact ⟨by rw [there, cut.height], by rw [cut.height]; exact not_stateless⟩

/-- **The number of compressions told with an accepted signature** is that of the blocks that SHA-256 compresses for the
hashes of the BIP. -/
theorem verify_signature_compressions {chosenEngine : engine.Sha256Engine}
    {message signatureBytes context publicKey : Slice Std.U8} (allowed : message.length ≤ 2 ^ 61 - 384)
    {verified : verify.Verified}
    (returned : verify.verify_with_engine chosenEngine message signatureBytes context publicKey
      = ok (core.result.Result.Ok verified)) :
    verified.compressions.val = verificationCompressions (byteValues message.val) (byteValues signatureBytes.val)
      (byteValues context.val) (byteValues publicKey.val) := by
  unfold verify.verify_with_engine at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨tooLong, _, returned⟩ := first_part returned
  split at returned
  · simp at returned
  obtain ⟨checked, checked_is, returned⟩ := first_part returned
  have context_is := kept (context_new_spec context) checked_is
  cases checked with
  | none => simp at returned
  | some boundContext =>
  have short : context.length ≤ 255 := by
    by_contra too_long
    rw [ite_eq_right too_long] at context_is
    cases context_is
  rw [ite_eq_left short] at context_is
  obtain ⟨_, same_context, context_bytes, length_byte⟩ := context_is
  cases same_context
  obtain ⟨read, read_is, returned⟩ := first_part returned
  have key_is := kept (from_bytes_spec publicKey) read_is
  cases read with
  | Err refusal => simp at returned
  | Ok key =>
  obtain ⟨_, seed_is, stateless_is, stateful_is⟩ := key_is
  obtain ⟨decoded, decoded_is, returned⟩ := first_part returned
  cases decoded with
  | Err cause => simp at returned
  | Ok view =>
  obtain ⟨hashing, hashing_is, returned⟩ := first_part returned
  have from_zero : hashing.compressions.val = 0 := by
    unfold engine.HashEngine.new at hashing_is
    rw [Result.ok.injEq] at hashing_is
    rw [← hashing_is]
    rfl
  obtain ⟨hashes, hashes_are, returned⟩ := first_part returned
  have seeded := kept (new_spec hashing key.public_seed) hashes_are
  have seed_counted := new_counted hashes_are
  by_cases stateless : (byteValues signatureBytes.val)[0]? = some 255
  · have view_is := kept (decode_stateless_signature_spec signatureBytes stateless) decoded_is
    cases view with
    | Stateful other => exact absurd view_is (by simp)
    | Stateless view =>
    obtain ⟨bound, bound_returned, returned⟩ := first_part returned
    obtain ⟨bound_is, bound_short⟩ := kept (bound_message_spec boundContext _ context message short context_bytes
      length_byte allowed) bound_returned
    obtain ⟨⟨refusal, last⟩, last_is, returned⟩ := first_part returned
    have counted := verify_stateless_counted seeded view_is.2 (by omega) last_is
    rw [(verdict_told returned).2, told_exactly from_zero seed_counted counted (statelessBlocks_low _ _ _ _ (by omega)),
      verificationCompressions, List.getD_eq_getElem?_getD, stateless, bound_is, seed_is, stateless_is, stateful_is]
    rfl
  · have view_is := kept (decode_signature_spec signatureBytes stateless) decoded_is
    cases view with
    | Stateless other => exact absurd view_is (by simp)
    | Stateful view =>
    obtain ⟨indicator, there, _, cut⟩ := view_is
    have not_stateless : ¬ indicator = fxmssHeight := fun same => stateless (by rw [there, same]; rfl)
    obtain ⟨bound, bound_returned, returned⟩ := first_part returned
    obtain ⟨bound_is, bound_short⟩ := kept (bound_message_spec boundContext _ context message short context_bytes
      length_byte allowed) bound_returned
    obtain ⟨⟨refusal, last⟩, last_is, returned⟩ := first_part returned
    obtain ⟨rfl, count_is⟩ := verdict_told returned
    have counted := verify_stateful_counted (by rw [cut.path_length, cut.height]) last_is
    rw [count_is, told_exactly from_zero seed_counted counted (statefulBlocks_low _ _ (by omega) (by omega)),
      verificationCompressions, List.getD_eq_getElem?_getD, there, cut.height, bound_is, stateless_is]
    simp only [Option.getD_some, ite_eq_right not_stateless]
    rfl

/-- **The crate accepts a signature exactly when `shrincs_verify` of BIP 363 does, says which kind it is, and how many
blocks SHA-256 compressed**: for every key, every context, every message the BIP allows, and every string of bytes given
as a signature. -/
theorem verify_signature_spec (chosenEngine : engine.Sha256Engine)
    (message signatureBytes context publicKey : Slice Std.U8) (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify_with_engine chosenEngine message signatureBytes context publicKey ⦃ answer =>
      (Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true) ∧
      ∀ verified, answer = core.result.Result.Ok verified → KindIs (byteValues signatureBytes.val) verified.kind ∧
        verified.compressions.val = verificationCompressions (byteValues message.val) (byteValues signatureBytes.val)
          (byteValues context.val) (byteValues publicKey.val) ⦄ := by
  apply WP.spec_mono (with_its_answer
    (verify_signature_kind chosenEngine message signatureBytes context publicKey allowed))
  rintro answer ⟨⟨accepts, kind_is⟩, returned⟩
  refine ⟨accepts, fun verified told => ⟨kind_is verified told, ?_⟩⟩
  rw [told] at returned
  exact verify_signature_compressions allowed returned

/-! ## The verdict alone -/

/-- The first half of `verify_signature_spec`: accepted or refused, as the BIP says. -/
theorem verify_signature_verdict (chosenEngine : engine.Sha256Engine)
    (message signatureBytes context publicKey : Slice Std.U8) (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify_with_engine chosenEngine message signatureBytes context publicKey ⦃ answer =>
      Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true ⦄ :=
  WP.spec_mono (verify_signature_spec chosenEngine message signatureBytes context publicKey allowed)
    fun _ answered => answered.1

end ShrincsProofs.Rust.VerifyEvery
