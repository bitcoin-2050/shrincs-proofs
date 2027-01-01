# Replaying the proofs

`./reproduce.sh`, at the root of the repository, replays every proof from nothing in Docker. Clone the code beside the proofs first, as the [README](../README.md#replay-the-proofs) shows.

## How long it takes

| Command | What it does | Time |
| --- | --- | --- |
| `./reproduce.sh --quick` | replays every proof, in Rust and in C | about an hour and a half, the first time included |
| `./reproduce.sh` | the same, then puts mistakes in the code, which the proofs must refuse | about seven hours |
| `./reproduce.sh rust` | the proofs of the Rust alone | the 50 theorems take about six minutes on four cores |
| `./reproduce.sh c` | the proofs of the C alone | six hours and twenty minutes, or 46 minutes with `--quick` |

These times are those of a 64-bit ARM processor with 10 GB of memory. The first time, the command also builds the tools, in about half an hour on four cores. They take 10 GB of disk, and the proofs 10 GB of memory. Every tool is at a fixed version, and once they are built, nothing more is downloaded.

## What it prints

It starts with the Rust. It prints a line for each check, then the name of each theorem. Then comes the C. `./reproduce.sh c --quick` prints this, on one processor:

```text
check                                               result    count                      time
the C, read by clightgen, and its proofs, replayed  passed    47 theorems         43 min 11 s
the specification in Rocq, run on the same vectors  passed    176 vectors          2 min 33 s
the tests of this command itself                    passed    50 tests                    2 s
3 checks in 45 min 46 s: all passed.
```

## Mistakes put in the code

Without `--quick`, the command changes the code one instruction at a time and replays the proofs. Each change must make a proof fail: a proof that still passed on wrong code would prove nothing.

With 10 GB of memory, the changes of the C run one after the other, for five hours and a half. For each 10 GB more, one more of them runs at the same time. A check prints its line when it ends, so this one stays silent all that time.

## Good to know

- **Another processor.** `DOCKER_DEFAULT_PLATFORM=linux/amd64 ./reproduce.sh` runs it on x86-64, and `linux/arm64` on ARM. Docker emulates the processor you do not have. The proofs of the C took 44 minutes on x86-64, emulated on one processor, once the tools were built, which took an hour and three quarters.
- **The right version of the code.** The proofs keep the SHA-256 of each source file they read. The command takes the last commit of the code that has these files, and says which one.
- **CompCert.** The proofs of the C use it. It is made by INRIA, and free for research, teaching and personal use, not for a commercial one. The command says so before it downloads it.

## Without Docker

You need Lean 4.36.0 with the packages of `lake-manifest.json`, Charon and Aeneas (commit `6aaefc2b`), Rocq 9.2.1 with VST 2.17, CompCert 3.18 and `rocq-lean-import` 0.0.2, and the two repositories of the code beside this one. Lake downloads the packages into `.lake/packages`, and `lake exe cache get` spares you compiling Mathlib:

```sh
python3 tools/check_proofs.py --crate ../shrincs-rs --library ../shrincs --aeneas <folder of Aeneas>
```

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
