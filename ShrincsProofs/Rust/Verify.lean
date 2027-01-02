/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The verification of a signature with state (`src/verify.rs`), as Aeneas translated it, and what both paths share.
`ShrincsProofs/Rust/VerifyEvery.lean` joins them.
-/
import ShrincsProofs.Rust.MessageDigest
import ShrincsProofs.Rust.Signature
import ShrincsProofs.Rust.Fxmss

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.WotsC
open ShrincsProofs.Rust.MessageDigest ShrincsProofs.Rust.Signature ShrincsProofs.Rust.Fxmss

namespace ShrincsProofs.Rust.Verify

open bitcoin2050_shrincs

/-! ## Two hash values compared -/

/-- The comparison of two lists of the same length, byte after byte. -/
theorem all_same (left right : List Std.U8) (same_length : left.length = right.length) :
    List.allM (fun pair : Std.U8 × Std.U8 => match pair with
      | (first, second) => do
        let differ ← core.cmp.PartialEqU8.ne first second
        ok (decide ¬ differ = true)) (left.zip right)
      = ok (decide (byteValues left = byteValues right)) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => simp at same_length
  | cons first others induction_hypothesis =>
    cases right with
    | nil => simp at same_length
    | cons second more =>
      have rest := induction_hypothesis more (by simpa using same_length)
      by_cases same : first = second
      · subst same
        have others_decide : decide (byteValues (first :: others) = byteValues (first :: more))
            = decide (byteValues others = byteValues more) := decide_eq_decide.mpr (by simp [byteValues])
        rw [others_decide, ← rest, List.zip_cons_cons, List.allM]
        simp
      · have different : ¬ first.val = second.val := fun equal => same (UScalar.eq_of_val_eq equal)
        rw [List.zip_cons_cons, List.allM]
        simp [byteValues, core.cmp.impls.PartialEqU8.ne, same, different]
        rfl

theorem same_bytes_spec (left right : Array Std.U8 16#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 left right
      = ok (decide (byteValues left.val = byteValues right.val)) := by
  have lengths : left.length = right.length := by simp
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left lengths]
  exact all_same left.val right.val (by simp)

/-! ## The root of a stateful signature -/

/-- **`stateful_root_from_signature` is `fxmss_pubkey_from_sig` of the BIP.** -/
theorem stateful_root_spec (hashes : tweakable.TweakableHash) (view : signature.StatefulSignature)
    (messageDigest : Array Std.U8 32#usize) (pkSeed treePart : List Nat) (seeded : Seeded hashes pkSeed)
    (wots_is : wotsCSignatureBytes view.wots = slice treePart 0 514)
    (path_is : byteValues view.authentication_path.val = treePart.drop 514)
    (path_length : view.authentication_path.length = 16 * (255 - view.leaf.height.val)) :
    verify.stateful_root_from_signature hashes view messageDigest ⦃ result =>
      Seeded result.2 pkSeed ∧
      (match result.1 with
        | core.result.Result.Ok root => some (byteValues root.val)
        | core.result.Result.Err _ => none)
      = fxmssPublicKeyFromSignature view.leaf.index.val view.leaf.height.val treePart (byteValues messageDigest.val)
          pkSeed ⦄ := by
  have height_small : view.leaf.height.val ≤ 255 := by scalar_tac
  unfold verify.stateful_root_from_signature
  simp only [lift, bind_ok]
  have index_value : (core.convert.num.FromU64U32.from view.leaf.index).val = view.leaf.index.val := by simp
  apply WP.spec_bind (wots_c_public_key_from_signature_spec hashes view.wots messageDigest _ pkSeed seeded)
  rintro ⟨key, hashes1⟩ ⟨seeded1, key_is⟩
  simp only [uncurry_apply_pair]
  dsimp only at seeded1 key_is
  rw [index_value, wots_is] at key_is
  rw [fxmssPublicKeyFromSignature, ← key_is]
  cases key with
  | Err refusal =>
    simp only [WP.spec_ok, Option.map_none]
    exact ⟨seeded1, trivial⟩
  | Ok leafKey =>
    dsimp only
    apply WP.spec_bind (fxmss_root_from_leaf_spec hashes1 leafKey view.leaf view.authentication_path pkSeed seeded1
      (255 - view.leaf.height.val) path_length (by omega))
    rintro ⟨root, hashes2⟩ ⟨root_is, seeded2⟩
    simp only [uncurry_apply_pair, WP.spec_ok, Option.map_some]
    dsimp only at root_is seeded2
    refine ⟨seeded2, ?_⟩
    rw [root_is, path_is]
    rfl

/-! ## A stateful signature -/

/-- What `shrincs_verify` checks once the lengths are right: the root that the signature leads to is that of the
key. -/
def LeadsToTheRoot (view : signature.StatefulSignature) (bound : message_digest.BoundMessage) (key : verify.PublicKey)
    (treePart : List Nat) : Prop :=
  fxmssPublicKeyFromSignature view.leaf.index.val view.leaf.height.val treePart
    (statefulMessageDigest (byteValues view.randomizer.val) (byteValues key.public_seed.val)
      (byteValues key.stateful_root.val) view.leaf.height.val view.leaf.index.val (boundValues bound))
    (byteValues key.public_seed.val) = some (byteValues key.stateful_root.val)

theorem verify_stateful_spec (hashes : tweakable.TweakableHash) (view : signature.StatefulSignature)
    (bound : message_digest.BoundMessage) (key : verify.PublicKey) (treePart : List Nat)
    (seeded : Seeded hashes (byteValues key.public_seed.val))
    (wots_is : wotsCSignatureBytes view.wots = slice treePart 0 514)
    (path_is : byteValues view.authentication_path.val = treePart.drop 514)
    (path_length : view.authentication_path.length = 16 * (255 - view.leaf.height.val))
    (allowed : 57 + (boundValues bound).length < 2 ^ 61) :
    verify.verify_stateful hashes view bound key ⦃ result =>
      result.1 = none ↔ LeadsToTheRoot view bound key treePart ⦄ := by
  unfold verify.verify_stateful tweakable.TweakableHash.impl.hashing
  apply WP.spec_bind (encode_leaf_position_spec view.leaf.height view.leaf.index)
  intro position position_is
  simp only [bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (stateful_message_digest_spec hashes.hashing _ position bound _ _ position_is allowed)
  rintro ⟨digest, hashing1⟩ digest_is
  simp only [uncurry_apply_pair]
  dsimp only at digest_is
  apply WP.spec_bind (stateful_root_spec { hashes with hashing := hashing1 } view digest _ treePart seeded wots_is path_is
    path_length)
  rintro ⟨root, hashes2⟩ ⟨_, root_is⟩
  simp only [uncurry_apply_pair]
  dsimp only at root_is
  rw [digest_is] at root_is
  unfold LeadsToTheRoot
  rw [← root_is]
  cases root with
  | Err refusal => simp only [WP.spec_ok]; simp
  | Ok value =>
    simp only [same_bytes_spec, bind_ok]
    split
    · rename_i same
      have equal : byteValues value.val = byteValues key.stateful_root.val := of_decide_eq_true same
      simp only [WP.spec_ok, equal]
    · rename_i different
      have not_equal : ¬ byteValues value.val = byteValues key.stateful_root.val := fun equal =>
        different (decide_eq_true equal)
      simp only [WP.spec_ok]
      simp [not_equal]

/-! ## `shrincs_verify` -/

theorem public_key_size_spec : params.PUBLIC_KEY_SIZE_BYTES ⦃ size => size.val = 48 ⦄ := by
  have hash_bytes := hash_size
  unfold params.PUBLIC_KEY_SIZE_BYTES
  apply WP.spec_mono (Usize.mul_spec (by rw [hash_bytes]; scalar_tac))
  intro size size_is
  rw [size_is, hash_bytes]
  rfl

/-- The three parts of a public key of 48 bytes, and no other length. -/
theorem from_bytes_spec (bytes : Slice Std.U8) :
    verify.PublicKey.from_bytes bytes ⦃ result =>
      match result with
      | core.result.Result.Ok key => bytes.length = 48 ∧
          byteValues key.public_seed.val = slice (byteValues bytes.val) 0 16 ∧
          byteValues key.stateless_root.val = slice (byteValues bytes.val) 16 32 ∧
          byteValues key.stateful_root.val = slice (byteValues bytes.val) 32 48
      | core.result.Result.Err _ => bytes.length ≠ 48 ⦄ := by
  have hash_bytes := hash_size
  unfold verify.PublicKey.from_bytes
  dsimp only
  apply WP.spec_bind public_key_size_spec
  intro size size_is
  split
  · rename_i other_length
    simp only [WP.spec_ok]
    intro same
    have : Slice.len bytes = size := UScalar.eq_of_val_eq (by rw [Slice.len_val]; omega)
    simp [this] at other_length
  · rename_i exact_length
    have length_is : bytes.length = 48 := by
      have : bytes.length = size.val := by simpa using exact_length
      omega
    apply WP.spec_bind (hash_value_at_spec bytes 0#usize (by
      have : (0#usize : Std.Usize).val = 0 := rfl
      omega))
    intro seed seed_is
    apply WP.spec_bind (hash_value_at_spec bytes params.HASH_SIZE_BYTES (by omega))
    intro stateless_root stateless_root_is
    apply WP.spec_bind (Usize.mul_spec (x := 2#usize) (y := params.HASH_SIZE_BYTES) (by rw [hash_bytes]; scalar_tac))
    intro last last_is
    have last_at : last.val = 32 := by rw [last_is, hash_bytes]; rfl
    apply WP.spec_bind (hash_value_at_spec bytes last (by omega))
    intro stateful_root stateful_root_is
    simp only [WP.spec_ok]
    rw [hash_bytes] at stateless_root_is
    rw [last_at] at stateful_root_is
    exact ⟨length_is, by simpa using seed_is, stateless_root_is, stateful_root_is⟩

theorem longest_message_spec : params.MAX_MESSAGE_SIZE_BYTES ⦃ size => size.val = 2 ^ 61 - 384 ⦄ := by
  unfold params.MAX_MESSAGE_SIZE_BYTES
  obtain ⟨limit, limit_is, limit_value, _⟩ := value_of_spec (U64.ShiftLeft_IScalar_spec 1#u64 61#i32 (by simp) (by simp))
  have limit_at : limit.val = 2305843009213693952 := by
    have places : (61#i32 : Std.I32).toNat = 61 := by simp [IScalar.toNat]
    have one : (1#u64 : Std.U64).val = 1 := by simp
    have size_of_u64 : U64.size = 18446744073709551616 := by simp [U64.size, U64.numBits]
    rw [limit_value, places, one, size_of_u64, Nat.shiftLeft_eq]
  obtain ⟨size, size_is, size_value, _⟩ := value_of_spec (U64.sub_spec (x := limit) (y := 384#u64)
    (by rw [limit_at]; decide))
  simp only [limit_is, size_is, bind_ok, WP.spec_ok]
  have less : (384#u64 : Std.U64).val = 384 := by simp
  omega

/-- A signature that does not start with 255 is decoded as a stateful one, or refused. -/
theorem decode_signature_spec (signatureBytes : Slice Std.U8)
    (stateful : (byteValues signatureBytes.val)[0]? ≠ some 255) :
    signature.decode_signature signatureBytes ⦃ result =>
      match result with
      | core.result.Result.Ok (signature.SignatureView.Stateful view) =>
        ∃ indicator, (byteValues signatureBytes.val)[0]? = some indicator ∧
          WellFormed (byteValues signatureBytes.val) indicator ∧ CutAsTheBip (byteValues signatureBytes.val) indicator view
      | core.result.Result.Ok (signature.SignatureView.Stateless _) => False
      | core.result.Result.Err _ => ∀ indicator, (byteValues signatureBytes.val)[0]? = some indicator →
          ¬ WellFormed (byteValues signatureBytes.val) indicator ⦄ := by
  have bytes_length := byteValues_length signatureBytes.val
  have same_length : signatureBytes.val.length = signatureBytes.length := rfl
  unfold signature.decode_signature core.slice.Slice.is_empty
  simp only [bind_ok]
  split
  · rename_i empty
    have none_there : signatureBytes.length = 0 := by simpa using empty
    simp only [WP.spec_ok]
    intro indicator there
    rw [List.getElem?_eq_none (by omega)] at there
    cases there
  · rename_i not_empty
    have some_there : 0 < signatureBytes.length := by
      have : ¬ signatureBytes.length = 0 := by simpa using not_empty
      omega
    obtain ⟨indicator, indicator_is, indicator_read⟩ := Chains.byte_read signatureBytes 0#usize some_there
    have there : (byteValues signatureBytes.val)[0]? = some indicator.val := by
      rw [indicator_read, List.getD_eq_getElem?_getD]
      change _ = some (((byteValues signatureBytes.val)[0]?).getD 0)
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    simp only [indicator_is, bind_ok]
    split
    · rename_i stateless
      exact absurd (by rw [there, stateless, root_height]) stateful
    · apply WP.spec_mono (decode_stateful_spec indicator signatureBytes)
      intro result decoded
      split
      · exact ⟨indicator.val, there, decoded⟩
      · exact decoded
      · intro other other_there
        rw [there, Option.some.injEq] at other_there
        rw [← other_there]
        exact decoded

/-- The verification of the BIP, once the first byte is known. -/
theorem verifyStateful_iff (message bytes context pkSeed slRoot sfRoot : List Nat) (indicator : Nat)
    (there : bytes[0]? = some indicator) :
    verifyStateful message bytes context pkSeed slRoot sfRoot = true ↔ WellFormed bytes indicator ∧
      fxmssPublicKeyFromSignature (fromBytes (slice bytes 17 (17 + leafIndexSize (255 - indicator)))) indicator
        (bytes.drop (17 + leafIndexSize (255 - indicator)))
        (statefulMessageDigest (slice bytes 1 17) pkSeed sfRoot indicator
          (fromBytes (slice bytes 17 (17 + leafIndexSize (255 - indicator))))
          (bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ slRoot ++ message)) pkSeed = some sfRoot := by
  have first : bytes.getD 0 0 = indicator := by rw [List.getD_eq_getElem?_getD, there]; rfl
  unfold verifyStateful WellFormed
  simp only [first, fxmssHeight]
  split
  · rename_i wrong_length
    simp only [Bool.false_eq_true, false_iff]
    omega
  split
  · rename_i _ too_high
    simp only [Bool.false_eq_true, false_iff]
    exact fun both => both.1.2.2.1 too_high
  split
  · rename_i _ _ wrong_tree_part
    simp only [Bool.false_eq_true, false_iff]
    rw [List.length_drop] at wrong_tree_part
    omega
  rename_i right_length not_too_high right_tree_part
  rw [List.length_drop] at right_tree_part
  simp only [beq_iff_eq]
  constructor
  · exact fun leads => ⟨⟨by omega, by omega, not_too_high, by omega⟩, leads⟩
  · exact fun both => both.2

/-- Whether an answer accepts the signature. -/
def Accepts (answer : core.result.Result verify.Verified verify.VerifyError) : Prop :=
  ∃ verified, answer = core.result.Result.Ok verified

/-- What the crate calls an accepted signature is what its first byte says: 255 for one without state; for one with
state, the height of its leaf. -/
def KindIs (signature : List Nat) (kind : verify.SignatureKind) : Prop :=
  match kind with
  | verify.SignatureKind.Stateful leafHeight => signature[0]? = some leafHeight.val ∧ leafHeight.val ≠ 255
  | verify.SignatureKind.Stateless => signature[0]? = some 255

theorem verdict_spec (kind : verify.SignatureKind) (refusal : Option verify.VerifyError)
    (hashes : tweakable.TweakableHash) :
    verify.verdict kind refusal hashes ⦃ answer => (Accepts answer ↔ refusal = none) ∧
      ∀ verified, answer = core.result.Result.Ok verified → verified.kind = kind ⦄ := by
  unfold verify.verdict tweakable.TweakableHash.compressions engine.HashEngine.impl.compressions
  cases refusal with
  | none => simp [Accepts]
  | some cause => simp [Accepts]

/-- What both paths hash with the message is what the BIP says, and short enough for SHA-256. -/
theorem bound_message_spec (boundContext : message_digest.Context) (boundRoot : Array Std.U8 16#usize)
    (context message : Slice Std.U8) (short : context.length ≤ 255) (same_context : boundContext.bytes = context)
    (length_byte : boundContext.length_byte.val = context.length) (allowed : message.length ≤ 2 ^ 61 - 384) :
    message_digest.BoundMessage.new boundContext boundRoot message ⦃ bound =>
      boundValues bound = bigEndian 1 0 ++ bigEndian 1 (byteValues context.val).length ++ byteValues context.val
        ++ byteValues boundRoot.val ++ byteValues message.val ∧ 57 + (boundValues bound).length < 2 ^ 61 ⦄ := by
  have context_length : (byteValues context.val).length = context.length := byteValues_length context.val
  have message_length : (byteValues message.val).length = message.length := byteValues_length message.val
  have root_length := hash_value_length boundRoot
  apply WP.spec_mono (bound_new_spec boundContext boundRoot message (by rw [length_byte, same_context]))
  intro bound bound_is
  rw [same_context, ← context_length] at bound_is
  refine ⟨bound_is, ?_⟩
  rw [bound_is]
  simp only [List.length_append, bigEndian_length, root_length, message_length, context_length]
  omega

/-- The path with state, once the signature is cut: the verdict is that of the BIP, and the height told is that of the
leaf. -/
theorem verdict_with_state_spec (hashes : tweakable.TweakableHash) (view : signature.StatefulSignature)
    (boundContext : message_digest.Context) (key : verify.PublicKey) (context message : Slice Std.U8)
    (bytes : List Nat) (indicator : Nat) (seeded : Seeded hashes (byteValues key.public_seed.val))
    (there : bytes[0]? = some indicator) (well_formed : WellFormed bytes indicator)
    (cut : CutAsTheBip bytes indicator view) (short : context.length ≤ 255)
    (same_context : boundContext.bytes = context) (length_byte : boundContext.length_byte.val = context.length)
    (allowed : message.length ≤ 2 ^ 61 - 384) :
    (do
      let bound ← message_digest.BoundMessage.new boundContext key.stateless_root message
      let (refusal, lastHashes) ← verify.verify_stateful hashes view bound key
      verify.verdict (verify.SignatureKind.Stateful view.leaf.height) refusal lastHashes) ⦃ answer =>
        (Accepts answer ↔ verifyStateful (byteValues message.val) bytes (byteValues context.val)
          (byteValues key.public_seed.val) (byteValues key.stateless_root.val) (byteValues key.stateful_root.val) = true) ∧
        ∀ verified, answer = core.result.Result.Ok verified →
          verified.kind = verify.SignatureKind.Stateful view.leaf.height ⦄ := by
  apply WP.spec_bind (bound_message_spec boundContext _ context message short same_context length_byte allowed)
  rintro bound ⟨bound_is, bound_length⟩
  apply WP.spec_bind (verify_stateful_spec hashes view bound key _ seeded cut.wots cut.path
    (by rw [cut.path_length, cut.height]) bound_length)
  rintro ⟨refusal, lastHashes⟩ refusal_is
  simp only [uncurry_apply_pair]
  dsimp only at refusal_is
  apply WP.spec_mono (verdict_spec _ refusal lastHashes)
  rintro answer ⟨answer_is_verdict, kind_is⟩
  refine ⟨?_, kind_is⟩
  rw [answer_is_verdict, refusal_is, verifyStateful_iff _ _ _ _ _ _ indicator there]
  unfold LeadsToTheRoot
  rw [cut.height, cut.index, cut.randomizer, bound_is]
  simp [well_formed]

end ShrincsProofs.Rust.Verify
