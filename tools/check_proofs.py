#!/usr/bin/env python3
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Checks that the theorems of theorems.json are proved, about the sources whose digests are recorded.

It replays every proof from nothing and ends with the list of the theorems and their axioms. It refuses a
source that changed, a proof left open, an axiom that is not in the list, and any answer of Lean or Rocq
that it does not understand. It also refuses a theorem that no longer says what statements/ records, under
the same name: a statement made weaker, a definition or a specification changed. And it refuses a file of the
proofs that Git does not follow, because nobody else would have it. The Lean proofs are replayed a second time by
`leanchecker --fresh`, from the modules that no other imports: it checks every declaration under them, Mathlib and
Aeneas included, so that no downloaded compiled file is believed. With --aeneas, it also translates the Rust again and
refuses a difference. With --engine, it does the same for the crate built with an engine on the instructions of a
processor, whose folder is in engines/.

The Rust is proved against a specification in Lean, the C against one in Rocq. That they are the same function is
proved on both sides of one file, c/import/specification.txt, the Lean text as Rocq reads it: --crate exports it
again from Lean and refuses a difference, --library gives it to Rocq and replays the equality. Each works alone.

The same form as the checker of the P-521 Schnorr proofs, so that one reader runs both.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
from pathlib import Path

import ndjson_to_text_export

PROOFS_FOLDER = Path(__file__).resolve().parent.parent

LEAN_LEFT_OPEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "opaque")
ROCQ_LEFT_OPEN = (
    "Admitted", "admit", "give_up", "Axiom", "Axioms", "Parameter", "Parameters", "Conjecture",
    "Hypothesis", "Hypotheses", "Variable", "Variables", "Context", "bypass_check",
)

ONLY_ROCQ_SOURCES = shutil.ignore_patterns("*.vo*", "*.glob", ".*.aux")

LEAN_SOURCE_FOLDERS = ("ShrincsProofs/Spec", "ShrincsProofs/Export", "ShrincsProofs/Rust")
ROCQ_LIBRARY = "ShrincsProofsC"
ROCQ_TRANSLATION_LIBRARY = "ShrincsC"
# Where Rocq finds the translation of the C and its proofs, from the folder that holds both.
C_LIBRARY_OPTIONS = ("-Q", "translation", ROCQ_TRANSLATION_LIBRARY, "-Q", "proofs", ROCQ_LIBRARY)
# Where the proofs read the translation of the crate, and the files written by hand that it leaves to define.
RUST_TRANSLATION_FOLDER = "ShrincsProofs/Rust/Extracted"
# The crate has a build for each engine on the instructions of a processor. Its folder here has the same form as this
# repository, and holds only what differs: its files go over those of the default build.
ENGINES_FOLDER = "engines"
# In the list of an engine: the other one that its feature turns on too. The proofs of both are read in the same build.
ENGINE_UNDER = "over_engine"
# What a build takes from this repository before the files of its engine.
SHARED_BY_THE_BUILDS = ("ShrincsProofs", "tools", "lakefile.toml", "lake-manifest.json", "lean-toolchain")
# In the folder of an engine: what a processor answered to its instructions, and what compares it with their definitions.
INSTRUCTIONS_CHECKER = "instructions/CheckInstructions.lean"
ANSWERS_OF_PROCESSORS = "instructions/answers-*.txt"
# What the builds with an engine share of the definitions that Aeneas leaves to write: they are read, not printed.
STANDARD_LIBRARY_MODULE = "ShrincsProofs.Rust.StandardLibrary"
# The Lean specification that Rocq reads: the module that holds it, its last function, the text of its export.
EXPORTED_MODULE = "ShrincsProofs.Export.Specification"
EXPORTED_FUNCTION = "ShrincsProofs.Export.shrincsVerify"
EXPORTED_TEXT = "c/import/specification.txt"
# How the names of the modules of c/import start: they are in no library.
IMPORT_FOLDER_MODULES = ("ImportSpecification", "Same")
# What each section of theorems.json is proved in, and how a statement printed there names the modules it speaks of.
PROVERS = {"rust": "lean", "equality_in_lean": "lean", "c": "rocq", "steps_of_compcert": "rocq",
           "equality_in_rocq": "rocq"}
MODULES_NAMED = {"lean": r"^  \S+: (ShrincsProofs\.(?:Spec|Export)\.\S+)$",
                 # The name of the theorem itself, at the start of its line, says nothing of what it speaks of.
                 "rocq": r"(?<!^)\b((?:Specification|Program|Ends|CompCert|ImportSpecification|SameNumbers)\w*)\."}
# The signer passes structures by value: clightgen refuses the file without the second option. No function
# proved here does it.
CLIGHTGEN_OPTIONS = ("-normalize", "-fstruct-passing")

# Where Lake keeps the packages that the proofs use, compiled.
LEAN_PACKAGES = Path(".lake") / "packages"

# Where the C library keeps its files, and how one of them includes another.
LIBRARY_FOLDERS = ("src", "include")
INCLUDED_FILE = re.compile(r'^\s*#\s*include\s*[<"]([^>"]+)[>"]', re.MULTILINE)

# What the theorems say, as Lean and Rocq print it, and the digests of the files their words are defined in.
STATEMENTS_FOLDER = "statements"
SPECIFICATION_DIGESTS = "defining-files.sha256"
STATEMENTS_MARK = "STATEMENTS"
STATEMENTS_END_MARK = "END OF THE STATEMENTS"


class CheckError(Exception):
    """A reason to refuse the proofs."""


def read_theorems(proofs_folder):
    return json.loads((proofs_folder / "theorems.json").read_text())


# ---- The sources ----


def check_digests(digests_file, sources_folder):
    """Compares each source with the digest recorded when it was translated."""
    lines = digests_file.read_text().splitlines()
    if not lines:
        raise CheckError(f"{digests_file.name}: no digest")
    for line in lines:
        recorded_digest, source_name = line.split()
        source_bytes = (sources_folder / source_name).read_bytes()
        digest = hashlib.sha256(source_bytes).hexdigest()
        if digest != recorded_digest:
            raise CheckError(f"{source_name}: changed since its translation, SHA-256 {digest}")


def check_every_source_is_recorded(digests_file, library_folder):
    """Refuses a list that leaves out a file of the library: nothing would say that it changed. Each file of the list is
    looked at, so that those included through another one are found too."""
    recorded_names = [line.split()[1] for line in digests_file.read_text().splitlines()]
    for name in recorded_names:
        for included in INCLUDED_FILE.findall((library_folder / name).read_text()):
            for folder in LIBRARY_FOLDERS:
                included_name = os.path.normpath(f"{folder}/{included}")
                if (library_folder / included_name).is_file() and included_name not in recorded_names:
                    raise CheckError(f"{digests_file.name}: {name} includes {included_name}, which is not in it")


def files_of_the_proofs(proofs_folder):
    """Every file that Lean, clightgen and Rocq read here, and those that say what is proved."""
    files = [proofs_folder / name for name in ("theorems.json", "lakefile.toml", "lake-manifest.json",
                                               "lean-toolchain", "tools/statements.lean")]
    for folder in LEAN_SOURCE_FOLDERS:
        files += (proofs_folder / folder).rglob("*.lean")
    files += (proofs_folder / "c" / "proofs").glob("*.v")
    files += (proofs_folder / "c" / "import").glob("*.v")
    files.append(proofs_folder / EXPORTED_TEXT)
    files += (proofs_folder / "c" / "units").glob("*.c")
    files += proofs_folder.glob("*/translated-sources.sha256")
    files += (proofs_folder / STATEMENTS_FOLDER).iterdir()
    files += (file for file in (proofs_folder / ENGINES_FOLDER).rglob("*") if file.is_file())
    return sorted(files)


def check_git_follows(proofs_folder, files):
    """Refuses a file that a clone of the repository would not have."""
    names = [str(file.relative_to(proofs_folder)) for file in files]
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=proofs_folder, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True, check=False)
    if listed.returncode != 0:
        raise CheckError(f"{proofs_folder} is not a clone: Git cannot say which files it follows")
    followed_names = set(listed.stdout.split("\0"))
    unknown_names = [name for name in names if name not in followed_names]
    if unknown_names:
        raise CheckError(f"not followed by Git: {', '.join(unknown_names)}")


# ---- The statements ----


def modules_required(file):
    """The modules of this project that a file imports."""
    text = file.read_text()
    if file.suffix == ".lean":
        return re.findall(r"^import (ShrincsProofs\.[\w.]+)", text, re.MULTILINE)
    lists = re.findall(rf"^(From {ROCQ_LIBRARY} )?Require (?:Import |Export )?([^.]*)\.", text, re.MULTILINE)
    return [module for library, modules in lists for module in modules.split()
            if library or module.startswith(IMPORT_FOLDER_MODULES)]


def module_file(module):
    """The file of a module, from the folder of the proofs."""
    if module.startswith("ShrincsProofs."):
        return module.replace(".", "/") + ".lean"
    folder = "import" if module.startswith(IMPORT_FOLDER_MODULES) else "proofs"
    return f"c/{folder}/{module}.v"


def modules_under(proofs_folder, module):
    """Every module that this one imports, straight or through another."""
    found, to_read = set(), [module]
    while to_read:
        for required in modules_required(proofs_folder / module_file(to_read.pop())):
            if required not in found:
                found.add(required)
                to_read.append(required)
    return found


def modules_no_other_imports(proofs_folder, modules):
    """Those that are under none of the others. Checking them afresh checks every module of the list."""
    imported = set().union(*(modules_under(proofs_folder, module) for module in modules))
    return [module for module in modules if module not in imported]


def check_specification(proofs_folder):
    """The files that define what the statements speak of: their digests, and that none is missing."""
    digests_file = proofs_folder / STATEMENTS_FOLDER / SPECIFICATION_DIGESTS
    check_digests(digests_file, proofs_folder)
    names = [line.split()[1] for line in digests_file.read_text().splitlines()]
    for name in names:
        for module in modules_required(proofs_folder / name):
            if module_file(module) not in names:
                raise CheckError(f"{digests_file.name}: {name} rests on {module_file(module)}, which is not in it")
    return names


def check_statements(proofs_folder, section, output, build_folder, specification):
    """Compares the statements printed with those recorded, and the files they name with the specification."""
    recorded_file = proofs_folder / STATEMENTS_FOLDER / f"{section}.txt"
    printed_file = build_folder / f"statements-{section}.txt"
    printed_file.write_text(output)
    if not recorded_file.exists() or recorded_file.read_text() != output:
        raise CheckError(f"{recorded_file.name}: the theorems do not say what it records; what they say now "
                         f"is in {printed_file}")
    for module in re.findall(MODULES_NAMED[PROVERS[section]], output, re.MULTILINE):
        if module_file(module) not in specification:
            raise CheckError(
                f"{SPECIFICATION_DIGESTS}: a statement speaks of {module_file(module)}, which is not in it")


def lean_statement_questions(proofs_folder, statements):
    """The Lean text that prints each statement and the definitions it speaks of, between the marks."""
    read_modules = []
    for folder in (RUST_TRANSLATION_FOLDER, "ShrincsProofs/Spec"):
        names = (file.relative_to(proofs_folder).with_suffix("") for file in (proofs_folder / folder).rglob("*.lean"))
        read_modules += sorted(".".join(name.parts) for name in names)
    read_modules += [STANDARD_LIBRARY_MODULE, EXPORTED_MODULE]
    lines = ["import Lean", *(f"import {module}" for module in statements["modules"])]
    lines.append((proofs_folder / "tools" / "statements.lean").read_text())
    lines.append(f'run_cmd Lean.logInfo "{STATEMENTS_MARK}"')
    lines += [f"#statement_of {statement['theorem']} read_in {', '.join(read_modules)}"
              for statement in statements["theorems"]]
    lines.append(f'run_cmd Lean.logInfo "{STATEMENTS_END_MARK}"')
    return "\n".join([*lines, ""])


def rocq_statement_questions(require, statements):
    """The Rocq text that prints each statement, between two marks: the messages of the imports come before.
    The implicit arguments are part of what is said: they are printed too."""
    checks = [f"Check {statement['theorem']}." for statement in statements["theorems"]]
    return "\n".join([require, "Set Printing Implicit.", f'Goal True. idtac "{STATEMENTS_MARK}". Abort.', *checks,
                      f'Goal True. idtac "{STATEMENTS_END_MARK}". Abort.', ""])


def after_the_mark(output):
    """What Lean or Rocq printed between the marks. The messages of Lake and of the imports come before the
    first, those of the command given with --runner after the second."""
    _, mark, printed_statements = output.partition(f"{STATEMENTS_MARK}\n")
    if not mark:
        raise CheckError("no statement was printed")
    return printed_statements.partition(f"{STATEMENTS_END_MARK}\n")[0]


# ---- The text of the proofs ----


def without_comments(text, opening, closing, line_comment):
    """The text with its nested comments, line comments and strings blanked."""
    kept = []
    depth = 0
    position = 0
    while position < len(text):
        if text.startswith(opening, position):
            depth += 1
            position += len(opening)
        elif depth > 0 and text.startswith(closing, position):
            depth -= 1
            position += len(closing)
        elif depth > 0:
            position += 1
        elif line_comment and text.startswith(line_comment, position):
            line_end = text.find("\n", position)
            position = len(text) if line_end == -1 else line_end
        elif text[position] == '"':
            string_end = text.find('"', position + 1)
            position = len(text) if string_end == -1 else string_end + 1
        else:
            kept.append(text[position])
            position += 1
    return "".join(kept)


def words_left_open(text, language):
    """The words that would leave a proof open, outside comments and strings."""
    if language == "lean":
        code, forbidden_words = without_comments(text, "/-", "-/", "--"), LEAN_LEFT_OPEN
    else:
        code, forbidden_words = without_comments(text, "(*", "*)", None), ROCQ_LEFT_OPEN
    return [word for word in forbidden_words if re.search(rf"(?<![\w.]){word}(?![\w'])", code)]


def check_texts(files, language):
    if not files:
        raise CheckError(f"no {language} file to read")
    for file in files:
        found_words = words_left_open(file.read_text(), language)
        if found_words:
            raise CheckError(f"{file.name}: {', '.join(found_words)}")


# ---- The axioms ----


def lean_axioms(output, theorem):
    """The axioms that `#print axioms` gives for a theorem."""
    if f"'{theorem}' does not depend on any axioms" in output:
        return []
    answer = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", output)
    if answer is None:
        raise CheckError(f"{theorem}: no answer about its axioms")
    return [axiom.strip() for axiom in answer.group(1).split(",")]


def rocq_axioms(output, theorem):
    """The axioms that `Print Assumptions` gives, between the marks written around it."""
    answer = re.search(rf"BEGIN {re.escape(theorem)}\n(.*?)END {re.escape(theorem)}\n", output, re.DOTALL)
    if answer is None:
        raise CheckError(f"{theorem}: no answer about its axioms")
    if answer.group(1).strip() == "Closed under the global context":
        return []
    axioms = []
    # The type of an axiom goes on over the lines after its name: they start with spaces.
    for line in re.findall(r"^\S.*$", answer.group(1).replace("Axioms:\n", ""), re.MULTILINE):
        # A definition that Rocq took with a rule of its own, or with a check switched off: what it relies on is named.
        relied_on = re.fullmatch(r"[\w.']+ relies on (?:an? )?(.+)\.", line)
        axiom = relied_on or re.match(r"([\w.']+)\s*(?::|$)", line)
        if axiom is None:
            raise CheckError(f"{theorem}: an answer that is not understood: {line}")
        if axiom.group(1) not in axioms:
            axioms.append(axiom.group(1))
    if not axioms:
        raise CheckError(f"{theorem}: an answer that is not understood")
    return axioms


def check_axioms(theorem, axioms, allowed_axioms):
    unexpected_axioms = sorted(set(axioms) - set(allowed_axioms))
    if unexpected_axioms:
        raise CheckError(f"{theorem}: rests on {', '.join(unexpected_axioms)}")


# ---- Lean and Rocq ----


def stopped_by(signal_number):
    signal_name = signal.Signals(signal_number).name
    if signal_number == signal.SIGKILL:
        return f"stopped by {signal_name}, as a system short of memory does: the proofs need 10 GB"
    return f"stopped by {signal_name}"


def run(command, folder, environment=None):
    result = subprocess.run(
        command, cwd=folder, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        check=False,
    )
    command_text = " ".join(map(str, command))
    if result.returncode < 0:
        raise CheckError(f"{command_text}: {stopped_by(-result.returncode)}\n{result.stdout}")
    if result.returncode != 0:
        raise CheckError(f"{command_text}\n{result.stdout}")
    return result.stdout


def check_translation(proofs_folder, crate_folder, aeneas_folder, build_folder, runner):
    """Translates the crate again, and compares the result with the files that the proofs read."""
    output_folder = build_folder / "translation"
    if output_folder.exists():
        shutil.rmtree(output_folder)
    environment = dict(os.environ, CARGO_RUNNER=" ".join(runner) or "env")
    recorded_digests = (proofs_folder / "rust" / "translated-sources.sha256").read_bytes()
    try:
        run([proofs_folder / "tools" / "translate_rust.sh", crate_folder, aeneas_folder, build_folder,
             output_folder], proofs_folder, environment)
        written_digests = (proofs_folder / "rust" / "translated-sources.sha256").read_bytes()
    finally:
        # The script records the digests of what it read: the recorded ones stay the reference.
        (proofs_folder / "rust" / "translated-sources.sha256").write_bytes(recorded_digests)
    if written_digests != recorded_digests:
        raise CheckError("translated-sources.sha256: the crate is not the one the proofs speak of")
    compare_translation(proofs_folder, output_folder)


def compare_translation(proofs_folder, output_folder):
    """Every file that Aeneas wrote is the one that the proofs read, and the list of these files says the same. The others
    of their folder are written by hand: the digests of the definitions have them."""
    written_names = sorted(file.name for file in output_folder.iterdir())
    listed_names = sorted(read_theorems(proofs_folder)["rust"]["translated_files"])
    if written_names != listed_names:
        raise CheckError(f"Aeneas writes {', '.join(written_names) or 'nothing'}, and theorems.json lists "
                         f"{', '.join(listed_names)}")
    for name in written_names:
        translated = proofs_folder / RUST_TRANSLATION_FOLDER / name
        if (output_folder / name).read_bytes() != translated.read_bytes():
            raise CheckError(f"{name}: not what Aeneas writes for these sources")
    specification = check_specification(proofs_folder)
    for file in sorted((proofs_folder / RUST_TRANSLATION_FOLDER).iterdir()):
        if file.name not in written_names and f"{RUST_TRANSLATION_FOLDER}/{file.name}" not in specification:
            raise CheckError(f"{file.name}: neither written by Aeneas nor in {SPECIFICATION_DIGESTS}")


def check_exported_text(proofs_folder, runner):
    """Exports the specification from Lean again, and compares the text with the one that Rocq reads. The proofs of the
    Rust have been replayed just before: Lean has compiled the specification."""
    exported = run([*runner, "lake", "env", "leanexport", EXPORTED_MODULE, "--", EXPORTED_FUNCTION], proofs_folder)
    # What the runner prints is not part of the export: each of its records is one line between braces.
    records = [line for line in exported.splitlines() if line.startswith("{")]
    if "\n".join([*ndjson_to_text_export.convert(records), ""]) != (proofs_folder / EXPORTED_TEXT).read_text():
        raise CheckError(f"{EXPORTED_TEXT}: not what Lean exports for {EXPORTED_FUNCTION}")


def check_rust(proofs_folder, crate_folder, build_folder, runner):
    """Replays the proofs of the Rust, twice. Gives the theorems with their axioms."""
    check_specification(proofs_folder)
    check_digests(proofs_folder / "rust" / "translated-sources.sha256", crate_folder)
    files = []
    for folder in LEAN_SOURCE_FOLDERS:
        files += sorted((proofs_folder / folder).rglob("*.lean"))
    check_texts(files, "lean")

    # The outputs of this project only: the packages are somewhere else.
    earlier_outputs = proofs_folder / ".lake" / "build"
    if earlier_outputs.exists():
        shutil.rmtree(earlier_outputs)
    run([*runner, "lake", "build"], proofs_folder)
    return check_lean_theorems(proofs_folder, "rust", build_folder, runner)


def engines_proved(proofs_folder):
    """The engines that have a folder here, by the name of their feature in the crate."""
    return sorted(folder.name for folder in (proofs_folder / ENGINES_FOLDER).iterdir() if folder.is_dir())


def put_build_together(proofs_folder, engine, build_folder):
    """The folder of the proofs of the crate built with this engine: those of the default build, over them those of the
    engine that it turns on too, when there is one, and over them the files of the engine."""
    build_of_engine = build_folder / f"with-{engine}"
    if build_of_engine.exists():
        shutil.rmtree(build_of_engine)
    build_of_engine.mkdir()
    for name in SHARED_BY_THE_BUILDS:
        copy = shutil.copytree if (proofs_folder / name).is_dir() else shutil.copyfile
        copy(proofs_folder / name, build_of_engine / name)
    engine_folder = proofs_folder / ENGINES_FOLDER / engine
    engine_under = read_theorems(engine_folder)["rust"].get(ENGINE_UNDER)
    if engine_under is not None:
        if engine_under not in engines_proved(proofs_folder):
            raise CheckError(f"{engine}: its {ENGINE_UNDER} is {engine_under}, which has no folder here")
        # Its proofs alone: its list, its digests and the answers it was given are about another build.
        shutil.copytree(proofs_folder / ENGINES_FOLDER / engine_under / "ShrincsProofs",
                        build_of_engine / "ShrincsProofs", dirs_exist_ok=True)
    shutil.copytree(engine_folder, build_of_engine, dirs_exist_ok=True)
    (build_of_engine / "tools" / "translate_rust.sh").chmod(0o755)
    # The packages of this repository: Lake downloads and compiles nothing.
    (build_of_engine / ".lake").mkdir()
    (build_of_engine / LEAN_PACKAGES).symlink_to((proofs_folder / LEAN_PACKAGES).resolve())
    return build_of_engine


def check_engine(proofs_folder, engine, crate_folder, aeneas_folder, build_folder, runner):
    """Replays the proofs of the crate built with this engine, and compares the definitions of its instructions with the
    answers of a processor. Gives the theorems with their axioms, and the number of these answers."""
    build_of_engine = put_build_together(proofs_folder, engine, build_folder)
    outputs_folder = build_folder / f"outputs-{engine}"
    outputs_folder.mkdir(exist_ok=True)
    if aeneas_folder is not None:
        check_translation(build_of_engine, crate_folder, aeneas_folder, outputs_folder, runner)
    proved_statements = check_rust(build_of_engine, crate_folder, outputs_folder, runner)
    return proved_statements, check_instructions(build_of_engine, runner)


def check_instructions(build_of_engine, runner):
    """How many answers of a processor are those of the definitions. One that is not stops the check."""
    answers_files = sorted(build_of_engine.glob(ANSWERS_OF_PROCESSORS))
    if not answers_files:
        raise CheckError(f"{ANSWERS_OF_PROCESSORS}: no answer of a processor")
    for answers_file in answers_files:
        run([*runner, "lake", "env", "lean", "--run", INSTRUCTIONS_CHECKER, answers_file], build_of_engine)
    return sum(len(answers_file.read_text().splitlines()) for answers_file in answers_files)


def check_equality_in_lean(proofs_folder, build_folder, runner):
    """The text that Rocq reads is what Lean exports, and Lean proves that it is the specification of the Rust."""
    check_exported_text(proofs_folder, runner)
    return check_lean_theorems(proofs_folder, "equality_in_lean", build_folder, runner)


def check_lean_theorems(proofs_folder, section, build_folder, runner):
    """What the theorems of a section say, their proofs replayed by the second checker, and their axioms."""
    statements = read_theorems(proofs_folder)[section]
    specification = check_specification(proofs_folder)
    statements_file = build_folder / "Statements.lean"
    statements_file.write_text(lean_statement_questions(proofs_folder, statements))
    printed_statements = after_the_mark(run([*runner, "lake", "env", "lean", statements_file], proofs_folder))
    check_statements(proofs_folder, section, printed_statements, build_folder, specification)
    # Each of these passes checks again everything that the module imports.
    for module in modules_no_other_imports(proofs_folder, statements["modules"]):
        run([*runner, "lake", "env", "leanchecker", "--fresh", module], proofs_folder)
    return axioms_lean_gives(proofs_folder, statements, build_folder, runner)


def axioms_lean_gives(proofs_folder, statements, build_folder, runner):
    """Asks Lean, by `#print axioms`, what each theorem rests on, and refuses an axiom that is not allowed."""
    questions_file = build_folder / "Axioms.lean"
    questions = [f"import {module}" for module in statements["modules"]]
    questions += [f"#print axioms {statement['theorem']}" for statement in statements["theorems"]]
    questions_file.write_text("\n".join([*questions, ""]))
    output = run([*runner, "lake", "env", "lean", questions_file], proofs_folder)
    return axioms_of_theorems(statements, output, lean_axioms)


def check_c(proofs_folder, library_folder, build_folder, runner):
    """Replays the proofs of the C. Gives the theorems about its functions, with their axioms."""
    statements = read_theorems(proofs_folder)["c"]
    specification = check_specification(proofs_folder)
    digests_file = proofs_folder / "c" / "translated-sources.sha256"
    check_digests(digests_file, library_folder)
    check_every_source_is_recorded(digests_file, library_folder)
    check_texts(sorted((proofs_folder / "c" / "proofs").glob("*.v")), "rocq")

    rocq_folder = build_folder / "rocq"
    if rocq_folder.exists():
        shutil.rmtree(rocq_folder)
    (rocq_folder / "translation").mkdir(parents=True)
    for unit in statements["units"]:
        run([*runner, "clightgen", *CLIGHTGEN_OPTIONS, f"-I{library_folder / 'src'}", "-o",
             rocq_folder / "translation" / f"{unit}.v", proofs_folder / "c" / "units" / f"{unit}.c"],
            proofs_folder)
        run([*runner, "coqc", *C_LIBRARY_OPTIONS, f"translation/{unit}.v"], rocq_folder)
    shutil.copytree(proofs_folder / "c" / "proofs", rocq_folder / "proofs", ignore=ONLY_ROCQ_SOURCES)
    for proof in statements["proofs"]:
        run([*runner, "coqc", *C_LIBRARY_OPTIONS, f"proofs/{proof}.v"], rocq_folder)

    require = every_proof_of_the_c(statements)
    # The theorems that join the others are recorded after them.
    recorded = {"theorems": statements["theorems"] + joining_theorems(statements)}
    (rocq_folder / "Statements.v").write_text(rocq_statement_questions(require, recorded))
    printed_statements = after_the_mark(run([*runner, "coqc", *C_LIBRARY_OPTIONS, "Statements.v"], rocq_folder))
    check_statements(proofs_folder, "c", printed_statements, build_folder, specification)

    output = answers_of_rocq(rocq_axiom_questions(require, statements), rocq_folder, C_LIBRARY_OPTIONS, runner)
    return axioms_of_theorems(statements, output, rocq_axioms)


def every_proof_of_the_c(statements):
    """The Rocq line that loads every proof. Nothing is imported, so that every name is printed with its module."""
    return f"From {ROCQ_LIBRARY} Require {' '.join(statements['proofs'])}."


def joining_theorems(statements):
    """The theorems that speak of the whole library, and not of one of its functions."""
    return [{"function": "the whole library", "source": "c/proofs", "theorem": theorem}
            for theorem in statements.get("joined_by", [])]


def check_joining_theorems(proofs_folder, build_folder, runner):
    """The axioms of the theorems that join the others. The proofs of the C have been replayed just before."""
    statements = read_theorems(proofs_folder)["c"]
    joining = {**statements, "theorems": joining_theorems(statements)}
    questions = rocq_axiom_questions(every_proof_of_the_c(statements), joining)
    output = answers_of_rocq(questions, build_folder / "rocq", C_LIBRARY_OPTIONS, runner)
    return axioms_of_theorems(joining, output, rocq_axioms)


def check_steps_of_compcert(proofs_folder, build_folder, runner):
    """The theorems that join the end of the C to CompCert's own steps. They name what CompCert leaves open, so each has
    its own list of axioms. The proofs of the C have been replayed just before, and do not rest on these."""
    statements = read_theorems(proofs_folder)["steps_of_compcert"]
    specification = check_specification(proofs_folder)
    rocq_folder = build_folder / "rocq"
    for module in statements["modules"]:
        run([*runner, "coqc", *C_LIBRARY_OPTIONS, f"proofs/{module}.v"], rocq_folder)
    require = f"From {ROCQ_LIBRARY} Require {' '.join(statements['modules'])}."
    (rocq_folder / "Statements.v").write_text(rocq_statement_questions(require, statements))
    printed_statements = after_the_mark(run([*runner, "coqc", *C_LIBRARY_OPTIONS, "Statements.v"], rocq_folder))
    check_statements(proofs_folder, "steps_of_compcert", printed_statements, build_folder, specification)
    output = answers_of_rocq(rocq_axiom_questions(require, statements), rocq_folder, C_LIBRARY_OPTIONS, runner)
    return axioms_of_theorems(statements, output, rocq_axioms)


def rocq_axiom_questions(require, statements):
    """The Rocq text that asks for the axioms of each theorem, between two marks of its own."""
    questions = [require]
    for statement in statements["theorems"]:
        theorem = statement["theorem"]
        questions += [f'Goal True. idtac "BEGIN {theorem}". Abort.', f"Print Assumptions {theorem}.",
                      f'Goal True. idtac "END {theorem}". Abort.']
    return "\n".join([*questions, ""])


def answers_of_rocq(questions, folder, options, runner):
    (folder / "Questions.v").write_text(questions)
    return run([*runner, "coqc", *options, "Questions.v"], folder)


def check_equality_in_rocq(proofs_folder, build_folder, runner):
    """Rocq reads the Lean specification, and the proof that it is the one the C is proved against. The proofs of the C
    have been replayed just before: their folder holds that specification, compiled."""
    statements = read_theorems(proofs_folder)["equality_in_rocq"]
    specification = check_specification(proofs_folder)
    source_folder = proofs_folder / "c" / "import"
    check_texts(sorted(source_folder.glob("*.v")), "rocq")
    import_folder = build_folder / "rocq" / "import"
    shutil.copytree(source_folder, import_folder, ignore=ONLY_ROCQ_SOURCES)
    options = ["-Q", "../translation", ROCQ_TRANSLATION_LIBRARY, "-Q", "../proofs", ROCQ_LIBRARY]
    for module in statements["modules"]:
        run([*runner, "coqc", *options, f"{module}.v"], import_folder)
    require = f"Require {' '.join(statements['modules'])}."
    (import_folder / "Statements.v").write_text(rocq_statement_questions(require, statements))
    printed_statements = after_the_mark(run([*runner, "coqc", *options, "Statements.v"], import_folder))
    check_statements(proofs_folder, "equality_in_rocq", printed_statements, build_folder, specification)
    output = answers_of_rocq(rocq_axiom_questions(require, statements), import_folder, options, runner)
    return axioms_of_theorems(statements, output, rocq_axioms)


def commit_of(folder):
    """The commit the folder is at, and whether a followed file has changed since."""
    commit = run(["git", "rev-parse", "HEAD"], folder).strip()
    changes = run(["git", "status", "--porcelain", "--untracked-files=no"], folder).strip()
    return f"commit {commit}" + (", with changes not committed" if changes else "")


def allowed_axioms_of(section, statement):
    """Those of its section, or its own, for a theorem that may rest on what no other one may."""
    return statement["allowed_axioms"] if "allowed_axioms" in statement else section["allowed_axioms"]


def axioms_of_theorems(statements, output, read_axioms):
    """Each statement with its axioms, all of them allowed."""
    proved_statements = []
    for statement in statements["theorems"]:
        axioms = read_axioms(output, statement["theorem"])
        check_axioms(statement["theorem"], axioms, allowed_axioms_of(statements, statement))
        proved_statements.append((statement, axioms))
    return proved_statements


def print_proved(language, proved_statements):
    print(f"{language}: {len(proved_statements)} theorems")
    for statement, axioms in proved_statements:
        print(f"  {statement['function']} ({statement['source']}): {statement['theorem']}")
        print(f"    axioms: {', '.join(axioms) or 'none'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--crate", type=Path,
                        help="folder of the Rust crate; checks its proofs, and exports the Lean specification again")
    parser.add_argument("--library", type=Path,
                        help="folder of the C library; checks its proofs, and that both specifications agree")
    parser.add_argument("--aeneas", type=Path, help="folder of Aeneas; translates the crate again")
    parser.add_argument("--engine", choices=engines_proved(PROOFS_FOLDER),
                        help="with --crate: the proofs of the crate built with this feature, in place of the default one")
    parser.add_argument("--build", type=Path, default=PROOFS_FOLDER / "_build", help="folder for the outputs")
    parser.add_argument("--runner", default="", help="a command to put before Lean and Rocq")
    arguments = parser.parse_args()
    if arguments.crate is None and arguments.library is None:
        parser.error("nothing to check: give --crate, --library or both")
    if arguments.aeneas is not None and arguments.crate is None:
        parser.error("--aeneas translates the crate: give --crate")
    if arguments.engine is not None and (arguments.crate is None or arguments.library is not None):
        parser.error("--engine is about the crate alone: give --crate, and not --library")

    arguments.build.mkdir(parents=True, exist_ok=True)
    build_folder = arguments.build.resolve()
    runner = arguments.runner.split()
    proved_statements = {}
    try:
        check_git_follows(PROOFS_FOLDER, files_of_the_proofs(PROOFS_FOLDER))
        if arguments.engine is not None:
            aeneas_folder = arguments.aeneas.resolve() if arguments.aeneas is not None else None
            proved_statements[f"Rust with {arguments.engine}"], answers = check_engine(
                PROOFS_FOLDER, arguments.engine, arguments.crate.resolve(), aeneas_folder, build_folder, runner)
            print(f"{arguments.engine}: {answers} answers of a processor, the same as the definitions")
        elif arguments.crate is not None:
            crate_folder = arguments.crate.resolve()
            if arguments.aeneas is not None:
                check_translation(PROOFS_FOLDER, crate_folder, arguments.aeneas.resolve(), build_folder, runner)
            proved_statements["Rust"] = check_rust(PROOFS_FOLDER, crate_folder, build_folder, runner)
            proved_statements["Equality in Lean"] = check_equality_in_lean(PROOFS_FOLDER, build_folder, runner)
        if arguments.library is not None:
            proved_statements["C"] = check_c(PROOFS_FOLDER, arguments.library.resolve(), build_folder, runner)
            proved_statements["The whole C library"] = check_joining_theorems(PROOFS_FOLDER, build_folder, runner)
            proved_statements["The steps of CompCert"] = check_steps_of_compcert(PROOFS_FOLDER, build_folder, runner)
            proved_statements["Equality in Rocq"] = check_equality_in_rocq(PROOFS_FOLDER, build_folder, runner)
    except (CheckError, OSError) as error:
        print(f"refused: {error}", file=sys.stderr)
        return 1
    print(f"proofs: {commit_of(PROOFS_FOLDER)}")
    for language, statements in proved_statements.items():
        print_proved(language, statements)
    return 0


if __name__ == "__main__":
    sys.exit(main())
