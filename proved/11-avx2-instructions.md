# 11. The AVX2 instructions of x86-64

Many x86-64 processors have no instruction made for SHA-256, but they have AVX2: registers of 256 bits that hold eight words, and instructions that compute on the eight at once. The Rust crate can use them: this is its feature `x86-avx2`. It hashes eight blocks side by side, and computes whole public keys without leaving the registers between two hashes. That is another way to compute the same keys. The proof says that it gives the same bytes, and that it follows the BIP.

```text
A public key from a signature
 ├─ step by step    the crate walks, hashes, writes to memory     blocks 3, 5 and 6
 └─ whole           eight chains or eight trees side by side      this page
                                                          ──▶ the same 16 bytes,
                                                              the same number of compressions
```

The feature turns `x86-sha-ni` on too: this build has three engines, the portable one, the one of [block 9](9-x86-64-instructions.md) and this one. The verdict of [block 7](7-whole-verification.md) is proved again on it, with all that it rests on, and says the same, word for word. One theorem of block 3 asks for one thing more here, a bound on the number of blocks: see "Many blocks" below.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| The hash of 1 to 4 messages at the same time, on the SHA instructions | `sha256_x86_lanes::X86ShaNiLanes::compress_lanes, in this build`<br>[compress_lanes_spec](../engines/x86-sha-ni/ShrincsProofs/Rust/X86Lanes.lean#L797) | |
| Eight blocks at once | `avx2_hashes::after_blocks`<br>[after_blocks_spec](../engines/x86-avx2/ShrincsProofs/Rust/Avx2Rounds.lean#L468) | |
| Many blocks, on either kind of instructions | `instruction_lanes::sha_or_avx2::X86Lanes::run_whole, on blocks`<br>[run_whole_spec](../engines/x86-avx2/ShrincsProofs/Rust/Engine.lean#L193) | |
| Many blocks, each hashed from the state of the key | `tweakable::TweakableHash::hash_blocks, built with x86-avx2`<br>[hash_blocks_spec](../engines/x86-avx2/ShrincsProofs/Rust/HashedTogether.lean#L21) | |
| The public key of a one-time signature | `tweakable::TweakableHash::whole_key_from_signature`<br>[whole_key_gives](../engines/x86-avx2/ShrincsProofs/Rust/Avx2Keys.lean#L225) | |
| The public key of a FORS signature | `tweakable::TweakableHash::whole_fors_key_from_signature`<br>[whole_fors_key_gives](../engines/x86-avx2/ShrincsProofs/Rust/Avx2Fors.lean#L351) | |
| **The verdict, for every signature**, its kind and the number of its compressions, in this build | `verify::verify_with_engine, built with x86-avx2`<br>[verify_signature_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L372) | |

## Exactly what they say

- **The verdict.** It is the theorem of [block 7](7-whole-verification.md), word for word, with the same exact number of compressions. Here it holds for the three engines of this build, whichever `verify_with_engine` is given.
- **Eight blocks at once.** From any eight states and for any eight blocks, each place of the registers ends with what FIPS 180-4 gives for its own block. No place changes another.
- **Many blocks.** Each output is the one of its block, for any number of blocks that leaves room for eight more in a `usize`: the code goes by eight, and counts up to seven places past the last block. Every slice of Rust leaves that room, because its bytes, 64 for each block, are at most half of what a `usize` counts. The theorem of the verdict has no such condition: each call inside the crate is proved to keep the bound.
- **A whole key.** The crate asks its engine for it. Either the engine says that it did nothing, and the crate goes step by step, or it gives the right value, for any state the hashes start from, leaves the seed of the key as it was, and adds to the counter exactly the compressions of the steps it replaces. AVX2 does the second and the two other engines the first: this is read in the code, the theorem holds both ways. The key of a one-time signature is given for 35 chains at most, the most that the BIP has in one key.
- **The root of a tree** is climbed step by step in this build, as in block 6.

**What each instruction does** is written by hand, from the manual of Intel, in [Avx2.lean](../engines/x86-avx2/ShrincsProofs/Spec/Instructions/Avx2.lean). These definitions are believed, not proved. A real processor was asked 1,473 questions, through the 26 functions of `core::arch` that give a value, and each of its answers is the one of the definitions: the checker compares them again. That is a test. The definitions of block 9 are part of this build too.

**Not in the theorems:** `verify`, which in this build asks the processor which instructions it has, then chooses. The proof speaks of what each engine answers, not of this choice. Nor does it speak of what this engine does to sign or to make a key.

**Which version.** This build is the one of version 1.0.1 of the crate. The SHA-256 of each file read is in [translated-sources.sha256](../engines/x86-avx2/rust/translated-sources.sha256).

## Replay it

It is not part of the usual replay, so ask for it:

```sh
./reproduce.sh rust --engine x86-avx2 --quick
```

No such processor is needed: the proof is about the code, not about the computer that checks it.

---

[← The SHA-2 instructions of 64-bit Arm](10-arm-instructions.md) · [All the blocks](../README.md#what-is-proved)
