/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`verify` of the Rust crate, which chooses the engine itself. This file reads the default build alone: in the others,
`verify` asks the processor which instructions it has, and no proof speaks of its answer.
-/
import ShrincsProofs.Rust.VerifyEvery

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Verify

namespace ShrincsProofs.Rust.VerifyEvery

open bitcoin2050_shrincs

/-- The same for `verify`, which chooses the engine itself: in the default build of the crate, the one read here, it
takes the portable one. -/
theorem verify_spec (message signatureBytes context publicKey : Slice Std.U8) (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify message signatureBytes context publicKey ⦃ answer =>
      (Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true) ∧
      ∀ verified, answer = core.result.Result.Ok verified → KindIs (byteValues signatureBytes.val) verified.kind ∧
        verified.compressions.val = verificationCompressions (byteValues message.val) (byteValues signatureBytes.val)
          (byteValues context.val) (byteValues publicKey.val) ⦄ := by
  unfold verify.verify engine.Sha256Engine.fastest engine.Sha256Engine.portable
  simp only [bind_ok]
  exact verify_signature_spec _ message signatureBytes context publicKey allowed

/-- What `verify_spec` says, apart from the number of compressions. -/
theorem verify_kind (message signatureBytes context publicKey : Slice Std.U8)
    (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify message signatureBytes context publicKey ⦃ answer =>
      (Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true) ∧
      ∀ verified, answer = core.result.Result.Ok verified → KindIs (byteValues signatureBytes.val) verified.kind ⦄ :=
  WP.spec_mono (verify_spec message signatureBytes context publicKey allowed)
    fun _ answered => ⟨answered.1, fun verified told => (answered.2 verified told).1⟩

/-- The first half of `verify_spec`. -/
theorem verify_verdict (message signatureBytes context publicKey : Slice Std.U8)
    (allowed : message.length ≤ 2 ^ 61 - 384) :
    verify.verify message signatureBytes context publicKey ⦃ answer =>
      Accepts answer ↔ shrincsVerify (byteValues message.val) (byteValues signatureBytes.val) (byteValues context.val)
        (byteValues publicKey.val) = true ⦄ :=
  WP.spec_mono (verify_spec message signatureBytes context publicKey allowed) fun _ answered => answered.1

end ShrincsProofs.Rust.VerifyEvery
