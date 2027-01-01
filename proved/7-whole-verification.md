# 7. The whole verification

This is the result that the other blocks lead to. `verify_with_engine` in Rust and `shrincs_verify` in C accept a signature exactly when `shrincs_verify` of BIP 363 accepts it. On a blockchain, one signature that some nodes accept and others refuse splits the network in two.

```text
first byte of the signature
 ├─ 0 to 254   with state      digest ─▶ one-time key ─▶ climb in FXMSS ─▶ a root
 └─ 255        without state   digest ─▶ FORS key ─────▶ the hypertree ──▶ a root

accepted if this root is the one in the public key
```

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **The verdict, for every signature** | `verify::verify_with_engine`<br>[verify_signature_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L179) | `shrincs_verify`<br>[body_shrincs_verify](../c/proofs/VerifShrincsVerify.v#L592) |
| The same verdict, with the engine that the crate chooses | `verify::verify`<br>[verify_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L286) | |
| A public key read from its 48 bytes | `verify::PublicKey::from_bytes`<br>[from_bytes_spec](../ShrincsProofs/Rust/Verify.lean#L159) | |
| A signature with state, cut into its parts or refused | `signature::decode_signature`<br>[decode_signature_spec](../ShrincsProofs/Rust/Verify.lean#L213) | `shrincs_decode_signature`<br>[body_decode_signature](../c/proofs/VerifShrincsVerify.v#L320) |
| A signature without state, cut into its parts or refused | `signature::decode_stateless`<br>[decode_stateless_spec](../ShrincsProofs/Rust/StatelessSignature.lean#L75) | `shrincs_decode_stateless`<br>[body_decode_stateless](../c/proofs/VerifStatelessSignature.v#L54) |
| The root that a signature with state leads to | `verify::stateful_root_from_signature`<br>[stateful_root_spec](../ShrincsProofs/Rust/Verify.lean#L61) | `shrincs_stateful_root_from_signature`<br>[body_stateful_root_from_signature](../c/proofs/VerifVerify.v#L114) |
| Every function of the library keeps what the proofs of the others rely on | | [every_function_keeps_its_promise](../c/proofs/LinkingLibrary.v#L16) |

## Exactly what they say

**In Rust.** With the portable engine, for every key, every context, every message of 2^61 - 384 bytes at most and every string of bytes given as a signature, `verify_with_engine` returns, without a panic, and accepts exactly when the BIP accepts. `verify` chooses the engine itself. In the default build of the crate it takes the portable one, and the theorem says the same of it.

**In C.** For every key, every context, every message and every string of bytes given as a signature, of any length the memory holds, `shrincs_verify` returns `SHRINCS_OK` exactly when three things are true: the engine asked for is the portable one, the message has 2^61 - 384 bytes at most, and the BIP accepts. It reads the four inputs and the constants of the library. It writes only in the two outputs, which the caller may leave out. The inputs and the outputs are separate places of the memory. The theorem says what the function answers when it answers. That its loops end is read in the code: each one counts up to a bound.

**Reading a signature.** With state, it is cut where the BIP cuts it, and refused exactly when its lengths or its leaf index break the rules of the BIP. Without state, it has 5,777 bytes, cut where `slh_dsa_verify` cuts them, and any other length is refused. In C, the parts are not copied: they are read in the signature. The root that a signature with state leads to is that of `fxmss_pubkey_from_sig` of the BIP.

**Joining the C.** In the proofs of the C, a function that calls another relies on the promise of the other. `every_function_keeps_its_promise` says that the library, as it is compiled, keeps every promise made, those of the small functions included. Three promises are believed instead: those of `memcpy`, `memset` and `memcmp`, whose code belongs to the C standard library.

**Not in the theorems:** the reason given for a refusal, what is told of an accepted signature, and the count of compressions.

---

[← Trees](6-trees.md) · [All the blocks](../README.md#what-is-proved) · [One specification →](8-one-specification.md)
