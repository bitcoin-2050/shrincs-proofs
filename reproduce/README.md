# Replaying the proofs

`./reproduce.sh`, at the root of the repository, replays the proofs of blocks 1 to 8 from nothing in Docker. Those of the engines, blocks 9, 10 and 11, are replayed with `--engine`, one at a time. Clone the code beside the proofs first, as the [README](../README.md#replay-the-proofs) shows.

## How long it takes

| Command | What it does | Time |
| --- | --- | --- |
| `./reproduce.sh --quick` | replays the proofs of blocks 1 to 8, in Rust and in C | about an hour and a half, the first time included |
| `./reproduce.sh` | the same, then puts mistakes in the code, which the proofs must refuse | about five hours and a half |
| `./reproduce.sh rust` | the proofs of the Rust alone | the 54 theorems take about six minutes on four cores |
| `./reproduce.sh c` | the proofs of the C alone | four hours and a half, or 41 minutes with `--quick` |
| `./reproduce.sh rust --engine <name> --quick` | the proofs of the Rust, then those of one engine | 18 minutes for `x86-sha-ni`, 21 for `arm-sha2` and 25 for `x86-avx2`, on five cores of an x86-64 processor with 7 GB of memory |

The other times are those of a 64-bit ARM processor. The C had 12 GB of memory, and needs 10. The first time, the command also builds the tools, in about half an hour on four cores. They take 10 GB of disk, and the proofs 10 GB of memory. Every tool is at a fixed version, and once they are built, nothing more is downloaded.

## What it prints

It starts with the Rust. It prints a line for each check, then the name of each theorem. Then comes the C. `./reproduce.sh c --quick` prints this, on four cores:

```text
check                                               result    count                      time
the C, read by clightgen, and its proofs, replayed  passed    51 theorems         38 min 52 s
the specification in Rocq, run on the same vectors  passed    176 vectors          2 min 01 s
the tests of this command itself                    passed    55 tests                    6 s

3 checks in 40 min 59 s: all passed.
```

## Mistakes put in the code

Without `--quick`, the command puts one mistake at a time, in the C or in the Lean translation of the Rust, and replays the proofs. Each mistake must make a proof fail: a proof that still passed on wrong code would prove nothing. A proof follows the text of the code, so it can also fail on a change that does no harm. What these mistakes show is that the proofs read the lines they change. That the code is right is what the theorems say.

With 10 GB of memory, the changes of the C run one after the other, for about four hours. For each 10 GB more, one more of them runs at the same time. A check prints its line when it ends, so this one stays silent all that time.

## The engine on the SHA instructions of x86-64

`./reproduce.sh rust --engine x86-sha-ni` replays the proofs of the Rust, then those of the same crate built with its engine on the SHA instructions of x86-64 processors: [block 9](../proved/9-x86-64-instructions.md). Without this option, nothing here rests on this engine. It runs on any processor. It translates this build of the crate again and compares, replays the same proofs over the new engine, then compares the definitions of the nine instructions with the answers of a real processor. Without `--quick`, it also puts mistakes in the instructions and in the engine, one at a time.

With a processor that has these instructions, you can ask it yourself, from the folder `engines/x86-sha-ni/instructions`:

```sh
rustc -O ask_x86_64.rs && ./ask_x86_64 | cmp - answers-x86_64.txt
```

## The engine on the SHA-2 instructions of 64-bit Arm

`./reproduce.sh rust --engine arm-sha2` does the same for the crate built with its engine on the SHA-2 instructions of 64-bit Arm processors: [block 10](../proved/10-arm-instructions.md). It runs on any processor too. With a processor that has these instructions, from the folder `engines/arm-sha2/instructions`:

```sh
rustc -O ask_aarch64.rs && ./ask_aarch64 | cmp - answers-aarch64.txt
```

## The engine on the AVX2 instructions of x86-64

`./reproduce.sh rust --engine x86-avx2` does the same for the crate built with its engine on the AVX2 instructions of x86-64 processors: [block 11](../proved/11-avx2-instructions.md). This build has the engine on the SHA instructions too, and its proofs are replayed with the others. It runs on any processor. With a processor that has AVX2, from the folder `engines/x86-avx2/instructions`:

```sh
rustc -O ask_avx2.rs && ./ask_avx2 | cmp - answers-avx2.txt
```

## Good to know

- **Another processor.** `DOCKER_DEFAULT_PLATFORM=linux/amd64 ./reproduce.sh` runs it on x86-64, and `linux/arm64` on ARM. Docker emulates the processor you do not have. The proofs of the C took 44 minutes on x86-64, emulated on one processor, once the tools were built, which took an hour and three quarters.
- **The right version of the code.** The proofs keep the SHA-256 of each source file they read. The command takes the last commit of the code that has these files, and says which one.
- **CompCert.** The proofs of the C use it. It is made by INRIA, and free for research, teaching and personal use, not for a commercial one. The command says so before it downloads it.

## Without Docker

You need Lean 4.37.1 with the packages of `lake-manifest.json`, Charon and Aeneas (the build of their commit `e70d34ee`), Rocq 9.2.1 with VST 2.17, CompCert 3.18 and `rocq-lean-import` 0.0.2, and the two repositories of the code beside this one. Lake downloads the packages into `.lake/packages`, and `lake exe cache get` spares you compiling Mathlib:

```sh
python3 tools/check_proofs.py --crate ../shrincs-rs --library ../shrincs --aeneas <folder of Aeneas>
```

With `--crate` and without `--library`, `--engine x86-sha-ni` checks the engine of block 9 in place of the default build, `--engine arm-sha2` that of block 10, and `--engine x86-avx2` that of block 11.

It translates the Rust again and compares, refuses a source whose SHA-256 changed, refuses `sorry`, `Admitted` and any axiom not listed, rebuilds everything, replays the Lean proofs with `leanchecker --fresh`, and ends with the list of the theorems and their axioms. It also compares what each theorem says, as Lean and Rocq print it, with [statements](../statements), and refuses a changed specification and a proof file that Git does not follow. `python3 -m unittest discover tests` tests the checker itself.

`--crate` alone needs Lean only, `--library` alone Rocq only. The specification passes from one to the other in the file `c/import/specification.txt`: the first exports it from Lean again and refuses a difference, the second gives it to Rocq.

## Running the specification

The specification runs too. On the test vectors of the library, made with the reference implementation of the BIP, it must answer as the reference did:

```sh
lake build check_vectors
.lake/build/bin/check_vectors ../shrincs/tests/data/reference-0e04c857.txt ../shrincs/tests/data/isolating-dfc4508.txt
```

The Rocq text runs on the same vectors, once `check_proofs.py` has built it:

```sh
cp -R c/vectors _build/vectors && cd _build/vectors
coqc -Q ../rocq/translation ShrincsC -Q ../rocq/proofs ShrincsProofsC ExtractSpecification.v
ocamlopt specification.mli specification.ml check_vectors.ml -o check_vectors
./check_vectors ../../../shrincs/tests/data/reference-0e04c857.txt ../../../shrincs/tests/data/isolating-dfc4508.txt
```
