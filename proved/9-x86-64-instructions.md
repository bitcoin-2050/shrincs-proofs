# 9. The SHA instructions of x86-64

Many x86-64 processors have instructions made for SHA-256. The Rust crate can use them: this is its feature `x86-sha-ni`. It is then a second way to compute the same hashes, and a mistake in it would make a fast computer and a slow one disagree on the same signature. The proof says that they agree, and that both follow the BIP.

```text
SHA-256 of a block, 64 rounds
 ├─ the portable code      one round at a time                  block 1
 └─ the instructions       two rounds at once, on 1 to 4 lanes  this page
                                                     ──▶ the same 32 bytes
```

The verdict of [block 7](7-whole-verification.md) is proved a second time, on the crate built with this feature, with all that it rests on. It says the same, word for word: only the proofs of the engine are new.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| The hash of 1 to 4 messages at the same time | `sha256_x86_lanes::X86ShaNiLanes::compress_lanes`<br>[compress_lanes_spec](../engines/x86-sha-ni/ShrincsProofs/Rust/X86Lanes.lean#L797) | |
| Many blocks, each hashed from the state of the key | `sha256_x86_lanes::hash_blocks_with_instructions`<br>[hash_blocks_with_instructions_spec](../engines/x86-sha-ni/ShrincsProofs/Rust/X86Hashes.lean#L85) | |
| **The verdict, for every signature**, its kind and the number of its compressions, in this build | `verify::verify_with_engine, built with x86-sha-ni`<br>[verify_signature_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L372) | |

## Exactly what they say

- **The verdict.** It is the theorem of [block 7](7-whole-verification.md), word for word, with the same exact number of compressions. Here it holds for the two engines of this build, the portable one and the one on the instructions, whichever `verify_with_engine` is given.
- **The lanes.** For 1, 2, 3 or 4 lanes, from any state and for any number of blocks, each lane ends with what FIPS 180-4 gives for its own blocks. No lane changes another.
- **Many blocks.** They go two by two, and the last one alone when their number is odd. Each output is the one of its block.

**What each instruction does** is written by hand, from the manual of Intel: nine short definitions, in [X86.lean](../engines/x86-sha-ni/ShrincsProofs/Spec/Instructions/X86.lean). They are believed, not proved. A real processor was asked 961 questions about them, and each of its answers is the one of the definitions: the checker compares them again. That is a test.

**Not in the theorems:** `verify`, which in this build asks the processor which instructions it has, then chooses. The proof speaks of what each engine answers, not of this choice.

**Which version.** This build is the one of version 1.0.1 of the crate. The SHA-256 of each file read is in [translated-sources.sha256](../engines/x86-sha-ni/rust/translated-sources.sha256). The other blocks are about the code that 1.0.0 and 1.0.1 share.

## Replay it

It is not part of the usual replay, so ask for it:

```sh
./reproduce.sh rust --engine x86-sha-ni --quick
```

No such processor is needed: the proof is about the code, not about the computer that checks it.

---

[← One specification](8-one-specification.md) · [All the blocks](../README.md#what-is-proved) · [The SHA-2 instructions of 64-bit Arm →](10-arm-instructions.md)
