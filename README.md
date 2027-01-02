# bitcoin2050-shrincs-proofs

**The Rust crate and the C library accept a SHRINCS signature exactly when BIP 363 accepts it. This is proved, and Lean and Rocq check the proofs.**

SHRINCS is a signature scheme for Bitcoin made only of hashes, to withstand a quantum computer. [BIP 363](https://github.com/SHRINCS/shrincs-bip/blob/dfc4508/SHRINCS.md) defines it (version 0.2.0). The proofs cover the whole verification, in portable code, in [Rust](https://github.com/bitcoin-2050/shrincs-rs) and in [C](https://github.com/bitcoin-2050/shrincs): every key, every message of a length the BIP allows, and any bytes given as a signature. In Rust, they also cover the engines on the instructions of a processor: the SHA ones of x86-64, the SHA-2 ones of 64-bit Arm, and AVX2.

The proofs of the C read its version 1.0.0. In version 1.0.1, the portable code that verifies a signature is the same: what changed is the engines for x86-64, the erasing of secrets and some comments. In Rust, the portable code that the proofs read is the same in versions 1.0.0 and 1.0.1, and the proofs of the engines are about 1.0.1.

The proofs of the Schnorr signatures on P-521 are in [p521-schnorr-proofs](https://github.com/bitcoin-2050/p521-schnorr-proofs).

- **121 theorems**: 70 in Lean for the Rust, 51 in Rocq for the C. Lean and Rocq are programs that check proofs.
- **Functions proved**: 42 in both languages, 7 in Rust only, 1 in C only. They are those of the portable code.
- **41,800 lines**, without a single `sorry` or `Admitted`, the two words that stand for a missing proof.

## What is proved

One short page for each block: first the tools, then the steps of a verification, in order.

| | Block | What it does | Rust | C |
| --- | --- | --- | ---: | ---: |
| 1 | [SHA-256](proved/1-sha256.md) | Turns any bytes into 32 bytes. Everything else is made of it. | 6 | 9 |
| 2 | [Addresses](proved/2-addresses.md) | Gives each hash its own place, so that none can replace another. | 10 | 9 |
| 3 | [Hashes under a key](proved/3-hashes.md) | Ties each hash to the public key and to its address. | 11 | 8 |
| 4 | [The message digest](proved/4-message-digest.md) | Binds the message to the key, and says what the signature must open. | 6 | 5 |
| 5 | [One-time signatures](proved/5-one-time-signatures.md) | Walks chains of hashes, up to a one-time public key. | 6 | 6 |
| 6 | [Trees](proved/6-trees.md) | Climbs from that key to the root of a tree. | 4 | 4 |
| 7 | [**The whole verification**](proved/7-whole-verification.md) | Reads the signature, runs the steps above, and gives the verdict. | 10 | 9 |
| 8 | [One specification](proved/8-one-specification.md) | Proves that the Rust and the C follow the same text. | 1 | 1 |
| 9 | [The SHA instructions of x86-64](proved/9-x86-64-instructions.md) | The hashes of block 1, made with instructions of the processor. Replayed [when you ask for it](reproduce/README.md#the-engine-on-the-sha-instructions-of-x86-64). | 3 | 0 |
| 10 | [The SHA-2 instructions of 64-bit Arm](proved/10-arm-instructions.md) | Whole keys and whole roots, computed in the registers of the processor. Replayed [when you ask for it](reproduce/README.md#the-engine-on-the-sha-2-instructions-of-64-bit-arm). | 6 | 0 |
| 11 | [The AVX2 instructions of x86-64](proved/11-avx2-instructions.md) | Eight hashes at once, and whole keys, for the x86-64 processors without SHA instructions. Replayed [when you ask for it](reproduce/README.md#the-engine-on-the-avx2-instructions-of-x86-64). | 7 | 0 |
| | | **Theorems** | **70** | **51** |

## Replay the proofs

One command replays blocks 1 to 8 from nothing, in Docker. Blocks 9, 10 and 11 are replayed one at a time, [when you ask for them](reproduce/README.md#the-engine-on-the-sha-instructions-of-x86-64). The code goes beside the proofs:

```sh
git clone https://github.com/bitcoin-2050/shrincs-proofs
git clone https://github.com/bitcoin-2050/shrincs-rs
git clone https://github.com/bitcoin-2050/shrincs
cd shrincs-proofs && ./reproduce.sh --quick
```

It takes about an hour and a half the first time, 10 GB of disk and 10 GB of memory. Without `--quick`, it also puts mistakes in the code, one at a time, and the proofs must refuse each of them: about five hours and a half. [More on replaying](reproduce/README.md): one language alone, other processors, without Docker.

## What it rests on

You trust the kernels of Lean and Rocq, the tools that read the Rust and the C, the export that carries the specification from Lean to Rocq, and your compiler. You also trust three functions of the C standard library, `memcpy`, `memset` and `memcmp`. That a verification in C always stops is proved too, if each call to these three functions returns and makes no array longer. The proofs speak of the verification, in portable code, and in Rust with the instructions of a processor too, whose meaning is taken from the manuals of Intel and Arm. Signing, the instructions that the C uses and the security of the scheme itself are outside. [ASSUMPTIONS.md](ASSUMPTIONS.md) says each point exactly.

Each run asks Lean (`#print axioms`) and Rocq (`Print Assumptions`) which axioms every theorem rests on. It lists them, and refuses any axiom that [theorems.json](theorems.json) does not allow: three in Lean, and in Rocq six and one rule of its kernel. Two theorems about the end of the C may also rest on four names of CompCert, and no other theorem may. ASSUMPTIONS.md names them all. `check_axioms`, in [tools/check_proofs.py](tools/check_proofs.py), does it.

## Where things are

| Folder | What is in it |
| --- | --- |
| [`ShrincsProofs/Spec`](ShrincsProofs/Spec) | BIP 363 written in Lean: short, and made to be read |
| [`ShrincsProofs/Export`](ShrincsProofs/Export) | the same text in a simple form, for Rocq, and the proof that it is the same |
| [`ShrincsProofs/Rust`](ShrincsProofs/Rust) | the proofs of the Rust |
| [`engines`](engines) | what changes in them for an engine on the instructions of a processor |
| [`c/proofs`](c/proofs), [`c/import`](c/import) | the proofs of the C, and the same text written in Rocq |
| [`c/units`](c/units), [`c/vectors`](c/vectors) | the file that `clightgen` reads, the whole library, and the program that runs the Rocq text on the test vectors |
| [`statements`](statements) | what each theorem says, printed by Lean and Rocq |
| [`reproduce`](reproduce), [`tools`](tools), [`tests`](tests) | the command, the checker and its tests |

Copyright 2026 Mounir R'Quiba. [MIT](LICENSE). To report a bug or send a change, read [CONTRIBUTING.md](CONTRIBUTING.md). Part of [Bitcoin 2050](https://bitcoin2050.org).
