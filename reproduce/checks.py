# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The checks of these proofs, in the order they run. ../reproduce.sh calls this program, once for each language."""

import pathlib
import sys

import run_checks
from library_alone import leave_the_library_alone
from matching_code import check_out_matching_code
from run_checks import Check, Command

PROOFS = pathlib.Path(__file__).resolve().parent.parent
# The name of the variable by which the tests get the folder of the C library.
LIBRARY_VARIABLE = "SHRINCS_LIBRARY"
# How the classes of tests that need something are named. Each image runs those of its prover.
WITH_LEAN, WITH_ROCQ = "WithLean", "WithRocq"

# What the checker prints: a title and a count for each group of theorems, then a line for each theorem.
RUST_THEOREMS = r"^(?:Rust|Equality in Lean): (\d+) theorems"
C_THEOREMS = r"^(?:C|The whole C library|Equality in Rocq): (\d+) theorems"
THEOREM_LINES = r"^proofs: |^\S.*: \d+ theorems|^  \S.*: \S+$"
# A test that is skipped is not counted.
PASSED_TESTS = r" \.\.\. ok$"
ANSWERED_VECTORS = r"^(\d+) vectors, 0 different"
SHORT_COMMIT_LENGTH = 10


def proof_check(options, *arguments):
    return Command((sys.executable, "tools/check_proofs.py", "--build", options.work / "build", *arguments), PROOFS)


def tests(*names, library=None):
    """The tests of the checker, by a part of the names of their classes; without the library, those that need none."""
    choice = [argument for name in names for argument in ("-k", name)]
    environment = {LIBRARY_VARIABLE: str(library)} if library else {}
    return Command((sys.executable, "-m", "unittest", "discover", "tests", "-v", *choice), PROOFS, environment)


def tests_with_rocq(library):
    """Most of them compile proofs again, for minutes: several run at once, as many as the memory allows.

    One at a time, they take more hours together than a command is given: each has its own limit instead.
    """
    return Command((sys.executable, "-B", "reproduce/run_tests.py", WITH_ROCQ), PROOFS,
                   {LIBRARY_VARIABLE: str(library)}, limits_itself=True)


def tests_of_this_command():
    return Check("the tests of this command itself",
                 (Command((sys.executable, "-B", "-m", "unittest", "discover", "-v", "-s", "reproduce"), PROOFS),),
                 PASSED_TESTS, "tests", is_quick=True)


def vectors_of(library):
    """The signatures that the BIP's reference made and judged."""
    return [path for kind in ("reference", "isolating")
            for path in sorted((library / "tests/data").glob(f"{kind}-*.txt"))]


def specification_in_lean(library):
    """The specification is a program too: on these signatures, it answers as the reference did."""
    return Check("the specification in Lean, run on the vectors of the BIP's reference",
                 (Command(("lake", "build", "check_vectors"), PROOFS),
                  Command((".lake/build/bin/check_vectors", *vectors_of(library)), PROOFS)),
                 ANSWERED_VECTORS, "vectors", is_quick=True)


def specification_in_rocq(options, library):
    """The same for the text in Rocq, that the proofs of the C have compiled: OCaml runs what Rocq extracts of it."""
    folder = options.work.resolve() / "build/vectors"
    return Check("the specification in Rocq, run on the same vectors", (
        Command(("rm", "-rf", folder), PROOFS),
        Command(("cp", "-R", "c/vectors", folder), PROOFS),
        Command(("coqc", "-Q", "../rocq/translation", "ShrincsC", "-Q", "../rocq/proofs", "ShrincsProofsC",
                 "ExtractSpecification.v"), folder),
        Command(("ocamlopt", "specification.mli", "specification.ml", "check_vectors.ml", "-o", "check_vectors"),
                folder),
        Command(("./check_vectors", *vectors_of(library)), folder),
    ), ANSWERED_VECTORS, "vectors", is_quick=True)


def rust_checks(options, crate, library):
    return [
        specification_in_lean(library),
        Check("the Rust, translated again, and its proofs, replayed",
              (proof_check(options, "--crate", crate, "--aeneas", options.aeneas),),
              RUST_THEOREMS, "theorems", is_quick=True, shown_pattern=THEOREM_LINES),
        Check("the tests that need Lean, mistakes put in the Rust included", (tests(WITH_LEAN, library=library),),
              PASSED_TESTS, "tests"),
        Check("the tests of the checker itself", (tests(),), PASSED_TESTS, "tests", is_quick=True),
        tests_of_this_command(),
    ]


def c_checks(options, library):
    return [
        Check("the C, read by clightgen, and its proofs, replayed",
              (proof_check(options, "--library", library),),
              C_THEOREMS, "theorems", is_quick=True, shown_pattern=THEOREM_LINES),
        specification_in_rocq(options, library),
        Check("the tests that need Rocq, mistakes put in the C included", (tests_with_rocq(library),),
              PASSED_TESTS, "tests"),
        tests_of_this_command(),
    ]


def code_of_the_proofs(language, history, options):
    """The folder of the code in this language, at the last commit that the proofs are about."""
    folder = options.work.resolve() / f"code-{language.lower()}"
    commit = check_out_matching_code(history, PROOFS / language.lower() / "translated-sources.sha256", folder)
    print(f"The {language}: commit {commit[:SHORT_COMMIT_LENGTH]}, the last one that these proofs are about")
    return folder


def main():
    parser = run_checks.option_parser(__doc__)
    parser.add_argument("--language", choices=("rust", "c"), required=True)
    parser.add_argument("--crate", type=pathlib.Path, required=True, help="the repository of the Rust, or its bundle")
    parser.add_argument("--library", type=pathlib.Path, required=True, help="the repository of the C, or its bundle")
    parser.add_argument("--aeneas", type=pathlib.Path, help="the folder of Charon and Aeneas, for the Rust")
    options = parser.parse_args()
    crate = code_of_the_proofs("Rust", options.crate, options)
    leave_the_library_alone(crate)
    library = code_of_the_proofs("C", options.library, options)
    if options.language == "rust":
        versions = (("lean", "--version"), ("rustc", "--version"))
        return run_checks.main(rust_checks(options, crate, library), options, versions)
    # Asked to opam: CompCert 3.18 still says of itself that it is 3.17.
    packages = [("opam", "list", "--installed", "--short", "--columns=name,installed-version", name)
                for name in ("coq-vst", "coq-compcert")]
    versions = (("coqc", "--version"), *packages, ("gcc", "--version"))
    return run_checks.main(c_checks(options, library), options, versions)


if __name__ == "__main__":
    sys.exit(main())
