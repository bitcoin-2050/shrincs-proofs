# bitcoin2050-shrincs-proofs

**The Rust crate and the C library accept a SHRINCS signature exactly when BIP 363 accepts it. This is proved, and Lean and Rocq check the proofs.**

SHRINCS is a signature scheme for Bitcoin made only of hashes, to withstand a quantum computer. [BIP 363](https://github.com/SHRINCS/shrincs-bip/blob/dfc4508/SHRINCS.md) defines it (version 0.2.0). The proofs cover the whole verification, in portable code, in [Rust](https://github.com/bitcoin-2050/shrincs-rs) and in [C](https://github.com/bitcoin-2050/shrincs): every key, every message of a length the BIP allows, and any bytes given as a signature.

The proofs of the Schnorr signatures on P-521 are in [p521-schnorr-proofs](https://github.com/bitcoin-2050/p521-schnorr-proofs).

- **97 theorems**: 50 in Lean for the Rust, 47 in Rocq for the C. Lean and Rocq are programs that check proofs.
- **Functions proved**: 42 in both languages, 7 in Rust only, 1 in C only.
- **22,800 lines**, without a single `sorry` or `Admitted`, the two words that stand for a missing proof.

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
| 7 | [**The whole verification**](proved/7-whole-verification.md) | Reads the signature, runs the steps above, and gives the verdict. | 6 | 5 |
| 8 | [One specification](proved/8-one-specification.md) | Proves that the Rust and the C follow the same text. | 1 | 1 |
| | | **Theorems** | **50** | **47** |

## Replay the proofs

One command replays everything from nothing, in Docker. The code goes beside the proofs:

```sh
git clone https://github.com/bitcoin-2050/shrincs-proofs
git clone https://github.com/bitcoin-2050/shrincs-rs
git clone https://github.com/bitcoin-2050/shrincs
cd shrincs-proofs && ./reproduce.sh --quick
```

It takes about an hour and a half the first time, 10 GB of disk and 10 GB of memory. Without `--quick`, it also puts mistakes in the code, one at a time, and the proofs must refuse each of them: about seven hours. [More on replaying](reproduce/README.md): one language alone, other processors, without Docker.

## What it rests on

You trust the kernels of Lean and Rocq, the tools that read the Rust and the C, the export that carries the specification from Lean to Rocq, and your compiler. You also trust three functions of the C standard library, `memcpy`, `memset` and `memcmp`. That the loops of the C end is read in the code, not proved. The proofs speak of the verification, in portable code: signing, the SHA instructions of a processor and the security of the scheme itself are outside. [ASSUMPTIONS.md](ASSUMPTIONS.md) says each point exactly.

## Where things are

| Folder | What is in it |
| --- | --- |
| [`ShrincsProofs/Spec`](ShrincsProofs/Spec) | BIP 363 written in Lean: short, and made to be read |
| [`ShrincsProofs/Export`](ShrincsProofs/Export) | the same text in a simple form, for Rocq, and the proof that it is the same |
| [`ShrincsProofs/Rust`](ShrincsProofs/Rust) | the proofs of the Rust |
| [`c/proofs`](c/proofs), [`c/import`](c/import) | the proofs of the C, and the same text written in Rocq |
| [`c/units`](c/units), [`c/vectors`](c/vectors) | the file that `clightgen` reads, the whole library, and the program that runs the Rocq text on the test vectors |
| [`statements`](statements) | what each theorem says, printed by Lean and Rocq |
| [`reproduce`](reproduce), [`tools`](tools), [`tests`](tests) | the command, the checker and its tests |

Copyright 2026 Mounir R'Quiba. [MIT](LICENSE). To report a bug or send a change, read [CONTRIBUTING.md](CONTRIBUTING.md). Part of [Bitcoin 2050](https://bitcoin2050.org).
