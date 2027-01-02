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
| **The verdict, for every signature**, and in Rust the kind of an accepted one and the number of its compressions | `verify::verify_with_engine`<br>[verify_signature_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L372) | `shrincs_verify`<br>[body_shrincs_verify](../c/proofs/VerifShrincsVerify.v#L592) |
| The same, with the engine that the crate chooses | `verify::verify`<br>[verify_spec](../ShrincsProofs/Rust/VerifyDefault.lean#L18) | |
| The verdict and the kind, without the number of compressions | `verify::verify_with_engine`<br>[verify_signature_kind](../ShrincsProofs/Rust/VerifyEvery.lean#L180) | |
| The verdict and the kind, with the engine that the crate chooses | `verify::verify`<br>[verify_kind](../ShrincsProofs/Rust/VerifyDefault.lean#L30) | |
| The verdict alone, a consequence of the first line | `verify::verify_with_engine`<br>[verify_signature_verdict](../ShrincsProofs/Rust/VerifyEvery.lean#L390) | |
| The verdict alone, with the engine that the crate chooses | `verify::verify`<br>[verify_verdict](../ShrincsProofs/Rust/VerifyDefault.lean#L40) | |
| A public key read from its 48 bytes | `verify::PublicKey::from_bytes`<br>[from_bytes_spec](../ShrincsProofs/Rust/Verify.lean#L159) | |
| A signature with state, cut into its parts or refused | `signature::decode_signature`<br>[decode_signature_spec](../ShrincsProofs/Rust/Verify.lean#L213) | `shrincs_decode_signature`<br>[body_decode_signature](../c/proofs/VerifShrincsVerify.v#L320) |
| A signature without state, cut into its parts or refused | `signature::decode_stateless`<br>[decode_stateless_spec](../ShrincsProofs/Rust/StatelessSignature.lean#L80) | `shrincs_decode_stateless`<br>[body_decode_stateless](../c/proofs/VerifStatelessSignature.v#L54) |
| The root that a signature with state leads to | `verify::stateful_root_from_signature`<br>[stateful_root_spec](../ShrincsProofs/Rust/Verify.lean#L61) | `shrincs_stateful_root_from_signature`<br>[body_stateful_root_from_signature](../c/proofs/VerifVerify.v#L114) |
| Every function of the library keeps what the proofs of the others rely on | | [every_function_keeps_its_promise](../c/proofs/LinkingLibrary.v#L16) |
| A call ends, whatever it is given | | [shrincs_verify_ends](../c/proofs/EndsVerify.v#L156) |
| A call that is never stuck returns | | [shrincs_verify_returns](../c/proofs/Returns.v#L41) |
| The steps of that proof are those of CompCert | | `Clight.step2`<br>[compcert_steps_are_these](../c/proofs/CompCertSteps.v#L16) |
| No run of a call is without end, said with the steps of CompCert alone | | `shrincs_verify`<br>[no_infinite_run_in_compcert](../c/proofs/CompCertEnds.v#L11) |

## Exactly what they say

**In Rust.** With the portable engine, for every key, every context, every message of 2^61 - 384 bytes at most and every string of bytes given as a signature, `verify_with_engine` returns, without a panic, and accepts exactly when the BIP accepts. When it accepts, it also says which kind of signature it is, and the theorem says that this is right: without state when the first byte is 255, and with state otherwise, with the height of the leaf, which is that byte. It also gives a number of compressions, and the theorem says which, exactly: see below. `verify` chooses the engine itself. In the default build of the crate it takes the portable one, and the theorem says the same of it.

**The number of compressions, in Rust.** The number that comes with an accepted signature is `verificationCompressions`, in [Compressions.lean](../ShrincsProofs/Spec/Compressions.lean): how many blocks of 64 bytes SHA-256 compresses for the hashes of the BIP. The block of `pk_seed`, which most of them start with, counts once. With state, the number depends only on the lengths of the message and of the context and on the height of the leaf: for a message of 32 bytes and no context, 256 at height 254 and 510 at height 0. Without state, it also depends on the signature, since each layer of the hypertree walks its chains from indexes that come from the value it signs: between 468 and 2,793 for the same message. The bounds that the BIP gives leave the block of `pk_seed` out, so they are one less. The crate adds to its counter where it compresses. The theorem is about the counter; that each block compressed is counted there is read in `src/engine.rs`, not proved.

**In C.** For every key, every context, every message and every string of bytes given as a signature, of any length the memory holds, `shrincs_verify` returns `SHRINCS_OK` exactly when three things are true: the engine asked for is the portable one, the message has 2^61 - 384 bytes at most, and the BIP accepts. It reads the four inputs and the constants of the library. It writes only in the two outputs, which the caller may leave out. The inputs and the outputs are separate places of the memory. The theorem says what the function answers when it answers. That it does answer is the next paragraph.

**The C always stops.** `shrincs_verify_ends` says that no run of a call of `shrincs_verify` goes on for ever, for every memory and every argument, even those that no caller should give. `memcpy`, `memset` and `memcmp` may answer anything and write anything, but each call to them returns, and none makes an array longer or takes one away. `shrincs_verify_returns` says that a call that is never stuck returns. Never stuck is a hypothesis of this theorem: it is what the proofs with VST are for, but that last link is not proved in Rocq ([ASSUMPTIONS.md](../ASSUMPTIONS.md), point 8). Of its 35 loops, 32 count one by one up to a bound. The other three are proved for a reason of their own: one takes lanes two by two, one takes bits eight by eight, and one hashes blocks four by four. This last one would start again from zero if it were asked for nearly 2^64 blocks: the proof shows that no run of the verification goes on that way.

**The steps are those of CompCert.** What a C program does, step by step, is written by CompCert. `shrincs_verify_ends` uses a copy of these steps, in [Ends.v](../c/proofs/Ends.v), which names nothing that CompCert leaves open. `compcert_steps_are_these` says that the copy is exact, and `no_infinite_run_in_compcert` says the end again with the steps of CompCert alone. These two theorems rest on four names of CompCert more than the others: point 1 of [ASSUMPTIONS.md](../ASSUMPTIONS.md#assumptions) says what they are. No other theorem rests on them.

**Reading a signature.** With state, it is cut where the BIP cuts it, and refused exactly when its lengths or its leaf index break the rules of the BIP. Without state, it has 5,777 bytes, cut where `slh_dsa_verify` cuts them, and any other length is refused. In C, the parts are not copied: they are read in the signature. The root that a signature with state leads to is that of `fxmss_pubkey_from_sig` of the BIP.

**Joining the C.** In the proofs of the C, a function that calls another relies on the promise of the other. `every_function_keeps_its_promise` says that the library, as it is compiled, keeps every promise made, those of the small functions included. Three promises are believed instead: those of `memcpy`, `memset` and `memcmp`, whose code belongs to the C standard library.

**Not in the theorems:** the reason given for a refusal; in C, also what is told of an accepted signature, its kind and its number of compressions.

---

[← Trees](6-trees.md) · [All the blocks](../README.md#what-is-proved) · [One specification →](8-one-specification.md)
