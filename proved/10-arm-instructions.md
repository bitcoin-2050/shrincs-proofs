# 10. The SHA-2 instructions of 64-bit Arm

Most 64-bit Arm processors, in phones, laptops and servers, have instructions made for SHA-256. The Rust crate can use them: this is its feature `arm-sha2`. It does more than hash faster. The crate hands it whole pieces of a verification, and the values stay in the registers of the processor from the first hash to the last. That is a second way to compute the same keys. The proof says that it gives the same bytes, and that both ways follow the BIP.

```text
A public key from a signature
 ├─ step by step    the crate walks, hashes, writes to memory     blocks 3, 5 and 6
 └─ whole           the engine does it all in the registers       this page
                                                          ──▶ the same 16 bytes,
                                                              the same number of compressions
```

The verdict of [block 7](7-whole-verification.md) is proved a second time, on the crate built with this feature, with all that it rests on. It says the same, word for word: only the proofs of the engine are new.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| The hash of 1 to 4 messages at the same time | `sha256_arm_lanes::ArmSha2Lanes::compress_lanes`<br>[compress_lanes_spec](../engines/arm-sha2/ShrincsProofs/Rust/ArmLanes.lean#L767) | |
| Many blocks, each hashed from the state of the key | `sha256_arm_lanes::ArmSha2Lanes::run_whole, on blocks`<br>[run_whole_spec](../engines/arm-sha2/ShrincsProofs/Rust/Engine.lean#L112) | |
| The root of a tree, climbed from a leaf | `tweakable::TweakableHash::whole_climb`<br>[whole_climb_gives](../engines/arm-sha2/ShrincsProofs/Rust/ArmWhole.lean#L44) | |
| The public key of a one-time signature | `tweakable::TweakableHash::whole_key_from_signature`<br>[whole_key_gives](../engines/arm-sha2/ShrincsProofs/Rust/ArmKeys.lean#L177) | |
| The public key of a FORS signature | `tweakable::TweakableHash::whole_fors_key_from_signature`<br>[whole_fors_key_gives](../engines/arm-sha2/ShrincsProofs/Rust/ArmFors.lean#L543) | |
| **The verdict, for every signature**, its kind and the number of its compressions, in this build | `verify::verify_with_engine, built with arm-sha2`<br>[verify_signature_spec](../ShrincsProofs/Rust/VerifyEvery.lean#L372) | |

## Exactly what they say

- **The verdict.** It is the theorem of [block 7](7-whole-verification.md), word for word, with the same exact number of compressions. Here it holds for the two engines of this build, the portable one and the one on the instructions, whichever `verify_with_engine` is given.
- **The lanes.** For 1, 2, 3 or 4 lanes, from any state and for any number of blocks, each lane ends with what FIPS 180-4 gives for its own blocks. No lane changes another.
- **A whole key or a whole root.** The crate asks its engine for it. Either the engine says that it did nothing, and the crate goes step by step, or it gives the right value, for any state the hashes start from, leaves the seed of the key as it was, and adds to the counter exactly the compressions of the steps it replaces. The portable engine does the first and the instructions the second: this is read in the code, the theorem holds both ways. A key has 35 chains at most, as in the BIP, and a path fewer than 32 levels: the crate asks for 9.

**What each instruction does** is written by hand, from the manual of Arm, in [Arm.lean](../engines/arm-sha2/ShrincsProofs/Spec/Instructions/Arm.lean). These definitions are believed, not proved. A real processor was asked 1,584 questions, through the 33 functions of `core::arch` that the crate calls, and each of its answers is the one of the definitions: the checker compares them again. That is a test.

**Not in the theorems:** `verify`, which in this build asks the processor which instructions it has, then chooses. The proof speaks of what each engine answers, not of this choice. Nor does it speak of what this engine does to sign or to make a key.

**Which version.** This build is the one of version 1.0.1 of the crate. The SHA-256 of each file read is in [translated-sources.sha256](../engines/arm-sha2/rust/translated-sources.sha256).

## Replay it

It is not part of the usual replay, so ask for it:

```sh
./reproduce.sh rust --engine arm-sha2 --quick
```

No such processor is needed: the proof is about the code, not about the computer that checks it.

---

[← The SHA instructions of x86-64](9-x86-64-instructions.md) · [All the blocks](../README.md#what-is-proved) · [The AVX2 instructions of x86-64 →](11-avx2-instructions.md)
