# What the proofs rest on

A proof checked by a machine is only as good as what it rests on. What is proved is in the [pages of the blocks](README.md#what-is-proved), with exactly what each theorem says. This page lists the assumptions of the proofs and their limits.

The Rust is checked by the kernel of Lean 4.36.0, then again by `leanchecker --fresh`. The C is checked by the kernel of Rocq 9.2.1, with VST 2.17 on the C semantics of CompCert 3.18. Each proof is tied to the exact source it read, by its SHA-256: `rust/translated-sources.sha256` and `c/translated-sources.sha256`. `python3 tools/check_proofs.py --crate <crate> --library <library> --aeneas <aeneas>` replays every proof from nothing and prints each theorem with its axioms.

Functions proved: 42 in both languages, 7 in Rust only, 1 in C only. These are functions of the verification; the signing, the making of keys and the stored state have no proof.

## Assumptions

1. **The kernels.** The small checker at the heart of Lean, and the one of Rocq. And the axioms each theorem lists: for Lean, the three of its logic (`propext`, `Classical.choice`, `Quot.sound`); for the C, the classical axioms VST uses: excluded middle (`Classical_Prop.classic`), extensionality of propositions (`Axioms.prop_ext`), of functions (`FunctionalExtensionality.functional_extensionality_dep`) and of sets (`Ensembles.Extensionality_Ensembles`), and two decision axioms of Rocq's real numbers (`ClassicalDedekindReals.sig_forall_dec` and `ClassicalDedekindReals.sig_not_dec`). The equality of point 3 rests on no axiom, but on a rule that Rocq's kernel applies to what comes from Lean, `definitional UIP`: two proofs of one equality are the same, as they are in Lean. Nothing else: the checker refuses any other axiom, a definition taken with a check of the kernel switched off, and any `sorry` or `Admitted`.
2. **The specification says what BIP 363 says.** It is short and meant to be read: [ShrincsProofs/Spec](ShrincsProofs/Spec), with examples the kernel checks. What each theorem says is in [statements](statements): read it too. The checker refuses a theorem that says anything else. It covers the whole verification, and it runs: it gives the verdict of the reference implementation on the 176 verification vectors of the C library (`tests/vectors`). That is a test, not a proof.
3. **One specification, two assistants.** The C is proved against a Rocq text, the eight files `c/proofs/Specification*.v`. That it defines the same function as the Lean one is proved in two steps. In Lean: the specification is the same as [its form for the export](ShrincsProofs/Export/Specification.lean), for every input. In Rocq: that form, read from Lean's export, is the same as the Rocq text, for every message, context and key and every signature made of bytes. Believe what carries the text from one to the other: `leanexport`, which comes with Lean and writes the definitions down; `tools/ndjson_to_text_export.py`, which writes the same records in the older format; and the plugin `rocq-lean-import`, which turns them into definitions of Rocq. Rocq's kernel checks that each definition is well formed, not that it is the one Lean had. Both texts were also run on the 176 vectors above and answer as the reference (`c/vectors` for the Rocq one): a test, not a proof.
4. **The translation of the Rust.** Charon and Aeneas turn the Rust into Lean. Believe that they keep its meaning, and that Aeneas's library describes Rust's integers, slices and loops as they are. Their programs come from their own builds, checked by their published SHA-256.
5. **The compilers.** The proof of the Rust reads the code as the nightly compiler of Charon sees it (nightly-2026-11-25); the crate is built by Rust 1.100. The proof of the C reads the code as `clightgen` sees it, on 64-bit ARM. For Linux and for macOS it writes two texts, which differ at the start of the five functions that take a parameter of one or two bytes: the proofs hold for both. The library is built by Clang or GCC. Believe that these agree, and that the compilers compile correctly. No proof here speaks of machine code.
6. **Overflow checks.** The Rust proof shows that no integer overflows, so the release build, which does not check, computes the same thing as the debug build that the translation reads.
7. **The C standard library.** The proofs of the C believe that `memcpy`, `memset` and `memcmp` do what the C standard says ([c/proofs/ProgramStandardLibrary.v](c/proofs/ProgramStandardLibrary.v)): their code is not in the library.
8. **Loops end.** VST proves that a result, if there is one, is right. The loops of the C end because each one counts up to a bound; that part is read, not proved by VST.
9. **The start of the C program.** That the source of the library writes the constants of FIPS 180-4 and the four zeros of H_msg_sl in its three constant variables is proved (`VerifConstants.constants_hold_what_the_specification_says`). Believe that a program starts with what its source writes in them, as the C standard says, and that nothing writes in them afterwards: they are `const`.

## Limits

- The engines on the instructions of 64-bit ARM and x86-64 processors, SHA or AVX2: the proofs read both libraries as they are built without them, with the portable code. Where two engines differ, the tests compare them.
- The erasure of secrets, which goes through a `volatile` pointer in C, and the time a signature takes, which must not depend on the key: tests measure them, no proof covers them. A verification handles public values and erases nothing.
- The signing, the making of keys, and the security of the scheme itself: no proof here covers them.
- A stored state restored from a backup: no proof about a library can prevent it.

## CompCert

The proofs of the C use CompCert, by INRIA, under its non-commercial licence, on the author's machine. The files that `clightgen` produces are not in this repository; `tools/check_proofs.py` produces them again.
