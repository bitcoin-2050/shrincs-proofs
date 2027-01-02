# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Tests of tools/check_proofs.py and tools/ndjson_to_text_export.py.

The tests that change an instruction of the code and expect the proof to fail need Lean, Rocq and
clightgen in the PATH, and the folders of the code:

    SHRINCS_LIBRARY=../shrincs python3 -m unittest discover tests
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROOFS_FOLDER = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROOFS_FOLDER / "tools"))

import check_proofs  # noqa: E402  (the folder is added to the path just above)
import ndjson_to_text_export  # noqa: E402
import proved_pages  # noqa: E402

LIBRARY_FOLDER = os.environ.get("SHRINCS_LIBRARY")
RUNNER = os.environ.get("SHRINCS_RUNNER", "").split()
NEEDS_THE_TOOLS = unittest.skipUnless(LIBRARY_FOLDER, "SHRINCS_LIBRARY is not set: Lean and Rocq are not called")
# Where Lake keeps the packages; a link to another folder works too.
LEAN_PACKAGES = Path(".lake") / "packages"


def replace_once(file, old_text, new_text):
    text = file.read_text()
    if text.count(old_text) != 1:
        raise AssertionError(f"{file.name}: {old_text!r} is there {text.count(old_text)} times")
    file.write_text(text.replace(old_text, new_text))


class CommandTests(unittest.TestCase):
    def test_passing_the_output_of_a_command_is_given_back(self):
        self.assertEqual(check_proofs.run(["echo", "proved"], PROOFS_FOLDER), "proved\n")

    def test_breaking_a_command_stopped_by_a_signal_is_refused_with_its_name(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "stopped by SIGSEGV"):
            check_proofs.run(["sh", "-c", "kill -SEGV $$"], PROOFS_FOLDER)

    def test_derived_a_command_killed_for_want_of_memory_says_how_much_it_needs(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "stopped by SIGKILL.*the proofs need 10 GB"):
            check_proofs.run(["sh", "-c", "kill -KILL $$"], PROOFS_FOLDER)


class DigestTests(unittest.TestCase):
    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name)
        self.source = self.folder / "indexes.rs"
        self.source.write_text("fn base_2b() {}\n")
        self.digests = self.folder / "digests"
        digest = hashlib.sha256(self.source.read_bytes()).hexdigest()
        self.digests.write_text(f"{digest}  indexes.rs\n")

    def test_passing_the_recorded_source_is_accepted(self):
        check_proofs.check_digests(self.digests, self.folder)

    def test_breaking_a_changed_source_is_refused(self):
        self.source.write_text("fn base_2b() { }\n")
        with self.assertRaisesRegex(check_proofs.CheckError, "indexes.rs: changed since its translation"):
            check_proofs.check_digests(self.digests, self.folder)

    def test_breaking_an_empty_list_of_digests_is_refused(self):
        self.digests.write_text("")
        with self.assertRaisesRegex(check_proofs.CheckError, "no digest"):
            check_proofs.check_digests(self.digests, self.folder)


class RecordedSourcesTests(unittest.TestCase):
    """The list of the digests of the C holds every file of the library that is read."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.library = Path(temporary_folder.name)
        for name, text in (("src/library.c", '#include <string.h>\n#include "keys.h"\n'),
                           ("src/keys.h", '#include "../include/library.h"\n#if ARM\n#include "arm.h"\n#endif\n'),
                           ("src/arm.h", ""), ("include/library.h", "")):
            (self.library / name).parent.mkdir(exist_ok=True)
            (self.library / name).write_text(text)
        self.digests = self.library / "digests"

    def check(self, *names):
        self.digests.write_text("".join(f"0  {name}\n" for name in names))
        check_proofs.check_every_source_is_recorded(self.digests, self.library)

    def test_passing_a_list_with_every_file_is_accepted(self):
        self.check("src/library.c", "src/keys.h", "src/arm.h", "include/library.h")

    def test_breaking_a_file_left_out_is_refused_with_the_one_that_includes_it(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "^digests: src/keys.h includes src/arm.h, which is not in it$"):
            self.check("src/library.c", "src/keys.h", "include/library.h")

    def test_neutral_a_header_of_the_system_does_not_count(self):
        (self.library / "src/library.c").write_text("#include <string.h>\n")
        self.check("src/library.c")


class TextTests(unittest.TestCase):
    def test_passing_a_closed_proof_is_accepted(self):
        self.assertEqual(check_proofs.words_left_open("theorem one : 1 = 1 := rfl", "lean"), [])
        self.assertEqual(check_proofs.words_left_open("Proof. reflexivity. Qed.", "rocq"), [])

    def test_breaking_every_word_that_leaves_a_proof_open_is_found(self):
        for word in check_proofs.LEAN_LEFT_OPEN:
            self.assertEqual(check_proofs.words_left_open(f"theorem one := by {word} ", "lean"), [word])
        for word in check_proofs.ROCQ_LEFT_OPEN:
            self.assertEqual(check_proofs.words_left_open(f"Proof. {word}.", "rocq"), [word])

    def test_breaking_a_word_after_a_nested_comment_is_found(self):
        self.assertEqual(check_proofs.words_left_open("/- a /- b -/ c -/ sorry", "lean"), ["sorry"])
        self.assertEqual(check_proofs.words_left_open("(* a (* b *) c *) Admitted.", "rocq"), ["Admitted"])

    def test_neutral_a_word_in_a_comment_or_a_string_does_not_count(self):
        self.assertEqual(check_proofs.words_left_open('-- sorry\n/- axiom -/ "admit"', "lean"), [])
        self.assertEqual(check_proofs.words_left_open('(* Admitted *) "Axiom"', "rocq"), [])

    def test_neutral_a_longer_name_does_not_count(self):
        self.assertEqual(check_proofs.words_left_open("theorem axiom_free := no_sorry", "lean"), [])

    def test_breaking_no_file_at_all_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "no lean file"):
            check_proofs.check_texts([], "lean")


class AxiomTests(unittest.TestCase):
    LEAN_ANSWER = "'Indexes.base_2b' depends on axioms: [propext,\n Quot.sound]\n"
    ROCQ_ANSWER = (
        "BEGIN Indexes.base_2b\nAxioms:\nLib.classic : forall P : Prop,\n  P \\/ ~ P\nLib.ext\n  : True\n"
        "END Indexes.base_2b\n"
    )

    def test_passing_the_axioms_are_read(self):
        self.assertEqual(check_proofs.lean_axioms(self.LEAN_ANSWER, "Indexes.base_2b"), ["propext", "Quot.sound"])
        self.assertEqual(check_proofs.rocq_axioms(self.ROCQ_ANSWER, "Indexes.base_2b"), ["Lib.classic", "Lib.ext"])

    def test_passing_a_theorem_without_axioms_is_read(self):
        lean_answer = "'Indexes.base_2b' does not depend on any axioms\n"
        rocq_answer = "BEGIN Indexes.base_2b\nClosed under the global context\nEND Indexes.base_2b\n"
        self.assertEqual(check_proofs.lean_axioms(lean_answer, "Indexes.base_2b"), [])
        self.assertEqual(check_proofs.rocq_axioms(rocq_answer, "Indexes.base_2b"), [])

    def test_breaking_a_theorem_without_an_answer_is_refused(self):
        for read_axioms, answer in (
            (check_proofs.lean_axioms, self.LEAN_ANSWER),
            (check_proofs.rocq_axioms, self.ROCQ_ANSWER),
        ):
            with self.assertRaisesRegex(check_proofs.CheckError, "Indexes.verify: no answer"):
                read_axioms(answer, "Indexes.verify")

    def test_passing_a_rule_of_the_kernel_is_read_once(self):
        answer = ("BEGIN Same.one\nAxioms:\nLean.eq relies on definitional UIP.\n"
                  "Lean.True relies on definitional UIP.\nEND Same.one\n")
        self.assertEqual(check_proofs.rocq_axioms(answer, "Same.one"), ["definitional UIP"])

    def test_breaking_a_definition_taken_with_a_check_switched_off_is_refused(self):
        answer = "BEGIN Same.one\nAxioms:\nLean.Acc relies on an unsafe hierarchy.\nEND Same.one\n"
        axioms = check_proofs.rocq_axioms(answer, "Same.one")
        with self.assertRaisesRegex(check_proofs.CheckError, "Same.one: rests on unsafe hierarchy"):
            check_proofs.check_axioms("Same.one", axioms, ["definitional UIP"])

    def test_breaking_a_line_that_names_no_axiom_is_refused(self):
        answer = "BEGIN Same.one\nAxioms:\nLean.Acc is assumed to be positive.\nEND Same.one\n"
        with self.assertRaisesRegex(check_proofs.CheckError, "Same.one: an answer that is not understood: Lean.Acc is"):
            check_proofs.rocq_axioms(answer, "Same.one")

    def test_breaking_an_axiom_out_of_the_list_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "Indexes.base_2b: rests on sorryAx"):
            check_proofs.check_axioms("Indexes.base_2b", ["propext", "sorryAx"], ["propext"])


class AxiomsOfCompCertTests(unittest.TestCase):
    """Two theorems may rest on what CompCert leaves open, each on its own list: no other theorem may."""

    STEPS, END = "CompCertSteps.compcert_steps_are_these", "CompCertEnds.no_infinite_run_in_compcert"
    PARAMETERS = {"Events.external_functions_sem", "Events.inline_assembly_sem"}
    PROPERTIES = {"Events.external_functions_properties", "Events.inline_assembly_properties"}

    def setUp(self):
        self.theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        self.section = self.theorems["steps_of_compcert"]

    def names_of_compcert(self, section, statement):
        return {axiom for axiom in check_proofs.allowed_axioms_of(section, statement) if axiom.startswith("Events.")}

    def check(self, theorem, axioms):
        statements = {**self.section, "theorems": [statement for statement in self.section["theorems"]
                                                   if statement["theorem"] == theorem]}
        return check_proofs.axioms_of_theorems(statements, "", lambda output, name: axioms)

    def test_passing_each_of_the_two_rests_on_its_own_list(self):
        self.check(self.STEPS, sorted(self.PARAMETERS))
        self.check(self.END, sorted(self.PARAMETERS | self.PROPERTIES))

    def test_breaking_what_only_the_second_may_rest_on_is_refused_to_the_first(self):
        with self.assertRaisesRegex(check_proofs.CheckError,
                                    f"^{self.STEPS}: rests on Events.external_functions_properties$"):
            self.check(self.STEPS, ["Events.external_functions_properties"])

    def test_neutral_a_theorem_without_a_list_keeps_that_of_its_section(self):
        for section in (self.theorems["rust"], self.theorems["c"]):
            for statement in section["theorems"]:
                self.assertEqual(check_proofs.allowed_axioms_of(section, statement), section["allowed_axioms"])

    def test_inverse_a_name_of_compcert_is_refused_to_a_theorem_of_the_c(self):
        section = self.theorems["c"]
        for name in sorted(self.PARAMETERS | self.PROPERTIES):
            with self.assertRaisesRegex(check_proofs.CheckError, f": rests on {name}$"):
                check_proofs.axioms_of_theorems(section, "", lambda output, theorem, axiom=name: [axiom])

    def test_derived_only_these_two_may_rest_on_a_name_of_compcert(self):
        allowed = {statement["theorem"]: names for section in self.theorems.values()
                   for statement in section["theorems"]
                   if (names := self.names_of_compcert(section, statement))}
        self.assertEqual(allowed, {self.STEPS: self.PARAMETERS, self.END: self.PARAMETERS | self.PROPERTIES})


def follow_with_git(folder):
    """Makes the folder a repository that follows every file in it."""
    for command in (["git", "init", "--quiet"], ["git", "add", "--all"]):
        subprocess.run(command, cwd=folder, check=True)


class GitTests(unittest.TestCase):
    """A proof that only the author has proves nothing to anyone else."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve()
        self.proof = self.folder / "Followed.lean"
        self.proof.write_text("theorem t : True := trivial\n")

    def test_passing_a_file_followed_by_git_is_accepted(self):
        follow_with_git(self.folder)
        check_proofs.check_git_follows(self.folder, [self.proof])

    def test_breaking_a_file_not_followed_by_git_is_refused(self):
        follow_with_git(self.folder)
        forgotten_file = self.folder / "Forgotten.lean"
        forgotten_file.write_text("theorem u : True := trivial\n")
        with self.assertRaisesRegex(check_proofs.CheckError, "^not followed by Git: Forgotten.lean$"):
            check_proofs.check_git_follows(self.folder, [self.proof, forgotten_file])

    def test_breaking_a_folder_that_is_not_a_clone_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "is not a clone"):
            check_proofs.check_git_follows(self.folder, [self.proof])

    def test_neutral_a_file_the_proofs_do_not_read_does_not_count(self):
        follow_with_git(self.folder)
        (self.folder / "notes.txt").write_text("mine\n")
        check_proofs.check_git_follows(self.folder, [self.proof])

    def test_derived_every_file_the_proofs_read_is_followed(self):
        files = check_proofs.files_of_the_proofs(PROOFS_FOLDER)
        names = {str(file.relative_to(PROOFS_FOLDER)) for file in files}
        self.assertLessEqual({"theorems.json", "statements/rust.txt", "statements/c.txt", "c/units/library.c",
                              "ShrincsProofs/Spec/Base2b.lean", "c/proofs/ProgramIndexes.v"}, names)
        if (PROOFS_FOLDER / ".git").exists():
            check_proofs.check_git_follows(PROOFS_FOLDER, files)


class StatementTests(unittest.TestCase):
    """The name of a theorem is nothing: what it says is what counts."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve() / "proofs"
        self.build_folder = Path(temporary_folder.name).resolve() / "build"
        self.build_folder.mkdir()
        not_copied = shutil.ignore_patterns(".git", ".lake", "_build", "generated-clightgen")
        shutil.copytree(PROOFS_FOLDER, self.folder, ignore=not_copied)

    def recorded(self, language):
        return (self.folder / "statements" / f"{language}.txt").read_text()

    def check(self, language, output):
        specification = check_proofs.check_specification(self.folder)
        check_proofs.check_statements(self.folder, language, output, self.build_folder, specification)

    def test_passing_the_recorded_statements_are_accepted(self):
        for language in ("rust", "c"):
            self.check(language, self.recorded(language))

    def test_breaking_a_weaker_statement_under_the_same_name_is_refused(self):
        weaker_statement = self.recorded("rust").replace("bits ≤ OfNat.ofNat 16", "bits ≤ OfNat.ofNat 4")
        self.assertNotEqual(weaker_statement, self.recorded("rust"))
        with self.assertRaisesRegex(check_proofs.CheckError, "^rust.txt: the theorems do not say what it records"):
            self.check("rust", weaker_statement)
        self.assertEqual((self.build_folder / "statements-rust.txt").read_text(), weaker_statement)

    def test_breaking_a_changed_specification_is_refused(self):
        for name in ("ShrincsProofs/Spec/Indexes.lean", "ShrincsProofs/Spec/Sha256.lean",
                     "ShrincsProofs/Spec/Compressions.lean", "c/proofs/SpecificationIndexes.v",
                     "c/proofs/ProgramIndexes.v",
                     "ShrincsProofs/Rust/Extracted/Crate.lean", "c/units/library.c"):
            with self.subTest(file=name):
                original = (self.folder / name).read_text()
                (self.folder / name).write_text(original + "\n")
                with self.assertRaisesRegex(check_proofs.CheckError, f"^{name}: changed since"):
                    self.check("rust", self.recorded("rust"))
                (self.folder / name).write_text(original)

    def test_breaking_a_defining_file_left_out_of_the_digests_is_refused(self):
        digests_file = self.folder / "statements" / "defining-files.sha256"
        lines = digests_file.read_text().splitlines(keepends=True)
        digests_file.write_text("".join(line for line in lines if "Spec/Base2b.lean" not in line))
        with self.assertRaisesRegex(check_proofs.CheckError, "rests on ShrincsProofs/Spec/Base2b.lean, which is not in it"):
            self.check("rust", self.recorded("rust"))

    def test_breaking_a_statement_that_speaks_of_an_unlisted_file_is_refused(self):
        digests_file = self.folder / "statements" / "defining-files.sha256"
        lines = digests_file.read_text().splitlines(keepends=True)
        # ProgramProved.v rests on it: both are taken out, so that only the statement tells.
        left_out = ("ProgramIndexes.v", "ProgramProved.v")
        digests_file.write_text("".join(line for line in lines if not line.rstrip().endswith(left_out)))
        with self.assertRaisesRegex(check_proofs.CheckError, "a statement speaks of c/proofs/ProgramIndexes.v"):
            self.check("c", self.recorded("c"))

    def leave_out_of_the_digests(self, *names):
        digests_file = self.folder / "statements" / "defining-files.sha256"
        lines = digests_file.read_text().splitlines(keepends=True)
        digests_file.write_text("".join(line for line in lines if not line.rstrip().endswith(names)))

    def test_breaking_what_it_means_to_end_left_out_of_the_digests_is_refused(self):
        # CompCertSteps.v rests on it: both are taken out, so that only the statement tells.
        self.leave_out_of_the_digests("c/proofs/Ends.v", "c/proofs/CompCertSteps.v")
        with self.assertRaisesRegex(check_proofs.CheckError, "a statement speaks of c/proofs/Ends.v"):
            self.check("c", self.recorded("c"))

    def test_breaking_a_changed_meaning_of_to_end_is_refused(self):
        ends_file = self.folder / "c" / "proofs" / "Ends.v"
        ends_file.write_text(ends_file.read_text().replace("Mem.valid_block before block ->", "False ->"))
        with self.assertRaisesRegex(check_proofs.CheckError, "^c/proofs/Ends.v: changed since"):
            self.check("c", self.recorded("c"))

    def test_neutral_the_file_that_proves_a_theorem_is_not_one_it_speaks_of(self):
        self.assertRegex(self.recorded("c"), r"(?m)^EndsVerify\.shrincs_verify_ends$")
        self.assertNotIn("EndsVerify.v", (self.folder / "statements" / "defining-files.sha256").read_text())
        self.check("c", self.recorded("c"))

    def test_inverse_the_same_file_named_inside_a_statement_is_one_it_speaks_of(self):
        statement = "EndsVerify.shrincs_verify_ends\n     : EndsVerify.something library.prog\n"
        (self.folder / "statements" / "c.txt").write_text(statement)
        with self.assertRaisesRegex(check_proofs.CheckError, "a statement speaks of c/proofs/EndsVerify.v"):
            self.check("c", statement)

    def test_derived_the_theorems_about_the_end_speak_of_the_call_of_the_library(self):
        statements = self.recorded("c")
        for theorem in ("EndsVerify.shrincs_verify_ends", "Returns.shrincs_verify_returns"):
            statement = statements.partition(f"\n{theorem}\n")[2].partition("\nReturns.")[0]
            self.assertIn("library.f_shrincs_verify", statement)
            self.assertIn("library.prog", statement)

    def test_breaking_an_answer_without_the_mark_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "^no statement was printed$"):
            check_proofs.after_the_mark("Warning: nothing\n")

    def test_neutral_messages_before_the_mark_do_not_count(self):
        self.assertEqual(check_proofs.after_the_mark("Warning: a hint\nSTATEMENTS\nt : True\n"), "t : True\n")

    def test_neutral_messages_after_the_last_mark_do_not_count(self):
        output = "STATEMENTS\nt : True\nEND OF THE STATEMENTS\nguard: 3 GB at most\n"
        self.assertEqual(check_proofs.after_the_mark(output), "t : True\n")

    def test_derived_every_theorem_has_its_statement_recorded(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        for statement in theorems["rust"]["theorems"]:
            self.assertIn(f"theorem {statement['theorem']} :", self.recorded("rust"))
        for statement in theorems["c"]["theorems"]:
            self.assertIn(f"{statement['theorem']}\n     : ", self.recorded("c"))


class EqualityTests(unittest.TestCase):
    """The Rust and the C are proved against two texts: that they say the same thing is proved, and checked here."""

    # A command that stands for Lean's exporter, whatever it is asked.
    EXPORTER = (sys.executable, "-c", "print(open('exported.ndjson').read())")
    RECORDS = ('{"in":1,"str":{"pre":0,"str":"Nat"}}', '{"il":1,"succ":0}')

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve() / "proofs"
        self.build_folder = Path(temporary_folder.name).resolve() / "build"
        self.build_folder.mkdir()
        not_copied = shutil.ignore_patterns(".git", ".lake", "_build", "generated-clightgen")
        shutil.copytree(PROOFS_FOLDER, self.folder, ignore=not_copied)

    def export(self, *records):
        (self.folder / "exported.ndjson").write_text("\n".join(["guard: 3 GB at most", *records, ""]))

    def test_passing_the_text_that_lean_exports_is_accepted(self):
        self.export(*self.RECORDS)
        (self.folder / check_proofs.EXPORTED_TEXT).write_text("1 #NS 0 Nat\n1 #US 0\n")
        check_proofs.check_exported_text(self.folder, self.EXPORTER)

    def test_breaking_a_text_that_lean_does_not_export_is_refused(self):
        self.export(*self.RECORDS)
        with self.assertRaisesRegex(check_proofs.CheckError, "^c/import/specification.txt: not what Lean exports"):
            check_proofs.check_exported_text(self.folder, self.EXPORTER)

    def test_breaking_a_changed_definition_of_the_equality_is_refused(self):
        specification = check_proofs.check_specification(self.folder)
        for name in ("ShrincsProofs/Export/Specification.lean", check_proofs.EXPORTED_TEXT,
                     "c/import/ImportSpecification.v", "c/import/SameNumbers.v"):
            with self.subTest(file=name):
                self.assertIn(name, specification)
                original = (self.folder / name).read_text()
                (self.folder / name).write_text(original + "\n")
                with self.assertRaisesRegex(check_proofs.CheckError, f"^{name}: changed since"):
                    check_proofs.check_equality_in_rocq(self.folder, self.build_folder, RUNNER)
                (self.folder / name).write_text(original)

    def test_breaking_an_equality_left_open_in_rocq_is_refused(self):
        file = self.folder / "c" / "import" / "SameVerify.v"
        proof, end, rest = file.read_text().rpartition("Qed.")
        file.write_text(proof + end.replace("Qed", "Admitted") + rest)
        with self.assertRaisesRegex(check_proofs.CheckError, "^SameVerify.v: Admitted$"):
            check_proofs.check_equality_in_rocq(self.folder, self.build_folder, RUNNER)

    def test_breaking_a_weaker_equality_under_the_same_name_is_refused(self):
        specification = check_proofs.check_specification(self.folder)
        for section, before, after in (("equality_in_lean", "signature context publicKey :", "signature context :"),
                                       ("equality_in_rocq", "byte < 256", "byte < 1")):
            with self.subTest(section=section):
                recorded = (self.folder / "statements" / f"{section}.txt").read_text()
                check_proofs.check_statements(self.folder, section, recorded, self.build_folder, specification)
                weaker = recorded.replace(before, after)
                self.assertNotEqual(weaker, recorded)
                with self.assertRaisesRegex(check_proofs.CheckError, f"^{section}.txt: the theorems do not say"):
                    check_proofs.check_statements(self.folder, section, weaker, self.build_folder, specification)

    def test_neutral_the_modules_of_a_library_are_not_taken_for_those_of_the_equality(self):
        file = self.folder / "c" / "import" / "Mixed.v"
        file.write_text("Require Import VST.floyd.proofauto.\nRequire Import SameNumbers.\n"
                        "From ShrincsProofsC Require Import SpecificationSha256.\n")
        self.assertEqual(check_proofs.modules_required(file), ["SameNumbers", "SpecificationSha256"])

    def test_derived_both_halves_end_on_the_function_that_is_exported(self):
        name_in_rocq = check_proofs.EXPORTED_FUNCTION.replace(".", "_")
        for section, name in (("equality_in_lean", check_proofs.EXPORTED_FUNCTION),
                              ("equality_in_rocq", name_in_rocq)):
            self.assertIn(name, (PROOFS_FOLDER / "statements" / f"{section}.txt").read_text())
        check_proofs.check_texts([*(PROOFS_FOLDER / "c" / "import").glob("*.v")], "rocq")


def text_of_the_other_system(clight):
    """What CompCert writes for the same C on a system that treats small parameters the other way. Where the caller
    leaves the top of the register as it was, a function that takes a parameter of one or two bytes starts by cutting it
    to its size; where the caller has done it, the function does nothing. Gives the text and the functions changed."""
    changed = []

    def with_the_other_start(definition):
        name, parameters, body = definition.group("name", "parameters", "body")
        small = re.search(r"\((_\w+), (tuchar|tushort)\)", parameters)
        if small is None:
            return definition.group(0)
        changed.append(name)
        parameter, size = small.groups()
        cut = f"(Sset {parameter} (Ecast (Etempvar {parameter} {size}) {size}))"
        start = re.match(rf"\(Ssequence\s+{re.escape(cut)}\s+", body)
        other_body = body[start.end():-1] if start else f"(Ssequence\n  {cut}\n  {body})"
        return definition.group(0).replace(body, other_body)

    function = re.compile(r"Definition f_(?P<name>\w+) := \{\|.*?fn_params := (?P<parameters>.*?);\n.*?"
                          r"fn_body :=\n(?P<body>.*?)\n\|\}\.", re.DOTALL)
    return function.sub(with_the_other_start, clight), changed


class OtherSystemTests(unittest.TestCase):
    """The proofs of the C hold for the text of Linux on 64-bit ARM and for that of macOS, whichever is written here."""

    SMALL_FUNCTION = """Definition f_shrincs_small := {|
  fn_return := tvoid;
  fn_params := ((_counter, tushort) :: nil);
  fn_body :=
(Sreturn None)
|}.
"""

    def test_passing_a_small_parameter_is_cut_first_on_the_other_system(self):
        text, changed = text_of_the_other_system(self.SMALL_FUNCTION)
        self.assertEqual(changed, ["shrincs_small"])
        cut = "(Sset _counter (Ecast (Etempvar _counter tushort) tushort))"
        self.assertIn(f"(Ssequence\n  {cut}\n  (Sreturn None))", text)

    def test_neutral_a_parameter_as_wide_as_a_register_changes_nothing(self):
        wide_function = self.SMALL_FUNCTION.replace("tushort", "tulong")
        self.assertEqual(text_of_the_other_system(wide_function), (wide_function, []))

    def test_inverse_the_other_text_of_the_other_text_is_the_first_one(self):
        text, _ = text_of_the_other_system(self.SMALL_FUNCTION)
        self.assertEqual(text_of_the_other_system(text)[0], self.SMALL_FUNCTION)


@NEEDS_THE_TOOLS
class OtherSystemWithRocqTests(unittest.TestCase):
    """The proofs of the C, once more, on the text of the other system."""

    # The functions that take a parameter of one or two bytes, and the files that prove them.
    FUNCTIONS = ["shrincs_encode_leaf_position", "shrincs_grind_block", "shrincs_grind_hash",
                 "shrincs_wots_c_public_key_from_signature", "shrincs_decode_stateful"]
    PROOFS = ("VerifTweakable", "VerifMessageDigest", "VerifWotsC", "VerifSignature")

    def test_neutral_the_proofs_hold_for_the_text_of_the_other_system(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        folder = Path(temporary_folder.name).resolve()
        translation = folder / "translation" / "library.v"
        translation.parent.mkdir()
        check_proofs.run([*RUNNER, "clightgen", *check_proofs.CLIGHTGEN_OPTIONS, f"-I{Path(LIBRARY_FOLDER) / 'src'}",
                          "-o", translation, PROOFS_FOLDER / "c" / "units" / "library.c"], PROOFS_FOLDER)
        text, changed = text_of_the_other_system(translation.read_text())
        self.assertEqual(sorted(changed), sorted(self.FUNCTIONS))
        translation.write_text(text)
        coqc = [*RUNNER, "coqc", *check_proofs.C_LIBRARY_OPTIONS]
        check_proofs.run([*coqc, "translation/library.v"], folder)
        shutil.copytree(PROOFS_FOLDER / "c" / "proofs", folder / "proofs", ignore=check_proofs.ONLY_ROCQ_SOURCES)
        # The statements of every file first, then the proofs of those that speak of these functions.
        for name in check_proofs.read_theorems(PROOFS_FOLDER)["c"]["proofs"]:
            check_proofs.run([*coqc, "-vos", f"proofs/{name}.v"], folder)
        for name in self.PROOFS:
            check_proofs.run([*coqc, "-vok", f"proofs/{name}.v"], folder)


class ChainOfModules(unittest.TestCase):
    """A folder with three modules, each of which imports the one before."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve()
        (self.folder / "ShrincsProofs").mkdir()
        self.write_module("First", "Mathlib.Data.Nat.Basic")
        self.write_module("Second", "ShrincsProofs.First")
        self.write_module("Third", "ShrincsProofs.Second")

    def write_module(self, name, *imports):
        text = "".join(f"import {module}\n" for module in imports)
        (self.folder / "ShrincsProofs" / f"{name}.lean").write_text(text)


class SecondCheckTests(ChainOfModules):
    """The Lean proofs are checked a second time, afresh, from the modules that no other imports."""

    def checked_afresh(self, *names):
        modules = [f"ShrincsProofs.{name}" for name in names]
        chosen = check_proofs.modules_no_other_imports(self.folder, modules)
        return [module.removeprefix("ShrincsProofs.") for module in chosen]

    def test_passing_the_last_module_of_a_chain_is_enough(self):
        self.assertEqual(self.checked_afresh("First", "Second", "Third"), ["Third"])

    def test_breaking_a_module_that_no_other_imports_is_checked_too(self):
        self.write_module("Third")
        self.assertEqual(self.checked_afresh("First", "Second", "Third"), ["Second", "Third"])

    def test_neutral_a_module_out_of_the_list_covers_nothing(self):
        self.assertEqual(self.checked_afresh("First", "Second"), ["Second"])

    def test_inverse_two_modules_over_the_same_one_are_both_checked(self):
        self.write_module("Fourth", "ShrincsProofs.Second")
        self.assertEqual(self.checked_afresh("Fourth", "Third", "Second", "First"), ["Fourth", "Third"])

    def test_derived_every_module_of_this_repository_is_checked_or_under_one_that_is(self):
        for section, prover in check_proofs.PROVERS.items():
            if prover != "lean":
                continue
            modules = check_proofs.read_theorems(PROOFS_FOLDER)[section]["modules"]
            checked = check_proofs.modules_no_other_imports(PROOFS_FOLDER, modules)
            covered = set(checked).union(*(check_proofs.modules_under(PROOFS_FOLDER, module) for module in checked))
            self.assertNotEqual(checked, [], section)
            self.assertEqual(set(modules) - covered, set(), section)


@NEEDS_THE_TOOLS
class SecondCheckWithLeanTests(ChainOfModules):
    """What the second check is for: a declaration that Lean was told not to check."""

    def test_inverse_a_false_declaration_in_a_module_below_is_refused(self):
        shutil.copy(PROOFS_FOLDER / "lean-toolchain", self.folder)
        (self.folder / "lakefile.toml").write_text('name = "try"\n\n[[lean_lib]]\nname = "ShrincsProofs"\n')
        # Lean is told not to check this declaration: `False`, proved by the proof of `True`.
        (self.folder / "ShrincsProofs" / "First.lean").write_text(
            "import Lean\nopen Lean\nset_option debug.skipKernelTC true in\n"
            "run_cmd Elab.Command.liftCoreM do addDecl (.thmDecl { name := `wrong, levelParams := [], "
            "type := mkConst ``False, value := mkConst ``True.intro })\n")
        with (self.folder / "ShrincsProofs" / "Third.lean").open("a") as last_module:
            last_module.write("theorem above : False := wrong\n")
        check_proofs.run([*RUNNER, "lake", "build", "ShrincsProofs.Third"], self.folder)
        with self.assertRaisesRegex(check_proofs.CheckError, "declaration type mismatch, 'wrong'"):
            check_proofs.run([*RUNNER, "lake", "env", "leanchecker", "--fresh", "ShrincsProofs.Third"], self.folder)


class ExportConversionTests(unittest.TestCase):
    META = '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}'

    def test_passing_each_record_keeps_its_number_and_its_fields(self):
        records = [
            self.META,
            '{"in":1,"str":{"pre":0,"str":"Nat"}}',
            '{"il":1,"succ":0}',
            '{"ie":0,"sort":1}',
            '{"ie":1,"app":{"fn":0,"arg":0}}',
            '{"ie":2,"natVal":"256"}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        ]
        self.assertEqual(
            ndjson_to_text_export.convert(records),
            ["1 #NS 0 Nat", "1 #US 0", "0 #ES 1", "1 #EA 0 0", "2 #ELN 256", "#AX 1 0"],
        )

    def test_breaking_another_format_version_is_refused(self):
        with self.assertRaisesRegex(ndjson_to_text_export.ConversionError, "format 4.0.0"):
            ndjson_to_text_export.convert([self.META.replace('"version":"3.1.0"}}', '"version":"4.0.0"}}')])

    def test_breaking_a_mutual_inductive_is_refused_by_name(self):
        record = json.dumps({"inductive": {"types": [{"name": 7, "numNested": 0}, {"name": 8, "numNested": 0}],
                                           "ctors": [], "recs": []}})
        with self.assertRaisesRegex(ndjson_to_text_export.ConversionError, "inductive type 7: mutual"):
            ndjson_to_text_export.convert([record])

    def test_neutral_blank_lines_and_a_second_quotient_change_nothing(self):
        records = ['{"quot":{"name":1}}', "", '{"quot":{"name":2}}']
        self.assertEqual(ndjson_to_text_export.convert(records), ["#QUOT"])

    def test_inverse_a_string_becomes_its_utf8_bytes(self):
        self.assertEqual(ndjson_to_text_export.convert(['{"ie":3,"strVal":"aé"}']), ["3 #ELS 61 C3 A9"])


class RepositoryTests(unittest.TestCase):
    def test_derived_the_pages_name_every_theorem_and_every_axiom(self):
        # The full name of a theorem is read in the file that its link leads to.
        listed_theorems = [theorem for page in proved_pages.pages_in_order(PROOFS_FOLDER)
                           for theorem in proved_pages.theorems_of_page(PROOFS_FOLDER, page)]
        assumptions = (PROOFS_FOLDER / "ASSUMPTIONS.md").read_text()
        for language in check_proofs.read_theorems(PROOFS_FOLDER).values():
            for statement in language["theorems"]:
                self.assertEqual(listed_theorems.count((statement["function"], statement["theorem"])), 1, statement)
            for theorem in language.get("joined_by", []):
                self.assertEqual(listed_theorems.count((None, theorem)), 1, theorem)
            for statement in language["theorems"]:
                for axiom in check_proofs.allowed_axioms_of(language, statement):
                    self.assertIn(f"`{axiom}`", assumptions)

    def test_derived_the_pages_give_the_number_of_functions_proved(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        rust_functions = {statement["function"] for statement in theorems["rust"]["theorems"]}
        # A function of the C is named after its Rust twin, or says which one it is.
        twins = {function.split("::")[-1]: function for function in rust_functions}
        c_functions = set()
        for statement in theorems["c"]["theorems"]:
            short_name = statement["function"].removeprefix("shrincs_").removesuffix("_portable")
            c_functions.add(statement.get("same_as_rust", twins.get(short_name, short_name)))
        expected = (str(len(rust_functions & c_functions)), str(len(rust_functions - c_functions)),
                    str(len(c_functions - rust_functions)))
        for page in ("README.md", "ASSUMPTIONS.md"):
            text = (PROOFS_FOLDER / page).read_text()
            counts = re.findall(
                r"Functions proved(?:\*\*)?: (\d+) in both languages, (\d+) in Rust only, (\d+) in C only\.", text)
            self.assertEqual(counts, [expected], page)

    def test_derived_a_function_that_names_its_rust_twin_names_one_that_is_proved(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        rust_functions = {statement["function"] for statement in theorems["rust"]["theorems"]}
        named_twins = {statement["same_as_rust"] for statement in theorems["c"]["theorems"] if "same_as_rust" in statement}
        self.assertLessEqual(named_twins, rust_functions)

    def test_derived_the_files_of_the_proofs_are_closed(self):
        lean_files = []
        for folder in check_proofs.LEAN_SOURCE_FOLDERS:
            lean_files += (PROOFS_FOLDER / folder).rglob("*.lean")
        check_proofs.check_texts(lean_files, "lean")
        check_proofs.check_texts([*(PROOFS_FOLDER / "c" / "proofs").glob("*.v")], "rocq")

    def test_derived_no_file_of_clightgen_is_kept_in_git(self):
        ignored = (PROOFS_FOLDER / ".gitignore").read_text()
        self.assertIn("/c/generated-clightgen/", ignored)


class CountTests(unittest.TestCase):
    """The number of compressions told with an accepted signature: what the theorem says of it, where it is proved."""

    COUNT = re.compile(r" ∧\s+Aeneas\.Std\.UScalar\.val verified\.compressions =\s+"
                       r"ShrincsProofs\.Spec\.verificationCompressions(?:\s+\(ShrincsProofs\.Rust\.Copies\.byteValues "
                       r"(message|signatureBytes|context|publicKey)\.val\)){4}$")
    # What a file says when it opens the engine: the counter itself, a function of one engine, or one that chooses.
    INSIDE_THE_ENGINE = re.compile(r"\bHashEngine\.count\b|_portable\b|\bunfold engine\.HashEngine\.(?:compress|hash)_")

    def proposition_of(self, theorem):
        """What the theorem says, without its name and without the list of the files that define its words."""
        recorded = (PROOFS_FOLDER / "statements" / "rust.txt").read_text()
        statement = recorded.split(f"theorem ShrincsProofs.Rust.VerifyEvery.{theorem} :\n")[1]
        return re.split(r"\n  (?=bitcoin2050_shrincs\.)", statement)[0]

    def test_passing_the_theorem_of_the_verdict_gives_the_number_of_compressions(self):
        for theorem in ("verify_signature_spec", "verify_spec"):
            self.assertRegex(self.proposition_of(theorem), self.COUNT)

    def test_breaking_a_bound_in_the_place_of_the_number_is_not_taken_for_it(self):
        bound = self.proposition_of("verify_signature_spec").replace("compressions =", "compressions ≤")
        self.assertNotRegex(bound, self.COUNT)

    def test_neutral_the_text_that_rocq_reads_does_not_speak_of_the_count(self):
        under_the_export = check_proofs.modules_under(PROOFS_FOLDER, check_proofs.EXPORTED_MODULE)
        self.assertIn("ShrincsProofs.Spec.Verify", under_the_export)
        self.assertNotIn("ShrincsProofs.Spec.Compressions", under_the_export)

    def test_derived_without_the_number_the_theorem_says_word_for_word_what_it_said_before(self):
        for theorem, earlier in (("verify_signature_spec", "verify_signature_kind"), ("verify_spec", "verify_kind")):
            self.assertEqual(self.COUNT.sub("", self.proposition_of(theorem)), self.proposition_of(earlier))

    def test_derived_two_files_of_the_count_look_inside_the_engine(self):
        """What its portable half counts, in every build, and what the whole engine counts, in one."""
        files = (PROOFS_FOLDER / "ShrincsProofs" / "Rust").glob("*Counts.lean")
        names = {file.name for file in files if self.INSIDE_THE_ENGINE.search(file.read_text())}
        self.assertEqual(names, {"PortableEngineCounts.lean", "EngineCounts.lean"})


class CopiedProofs(unittest.TestCase):
    """A copy of the proofs, to change what they speak of: a proof that still passed once the code is wrong would prove
    nothing."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        folder = Path(temporary_folder.name).resolve()
        self.build_folder = folder / "build"
        self.build_folder.mkdir()
        self.proofs_folder = folder / "proofs"
        not_copied = shutil.ignore_patterns(".git", ".lake", "_build", "generated-clightgen")
        shutil.copytree(PROOFS_FOLDER, self.proofs_folder, ignore=not_copied)
        # The copy reads the packages of this repository: Lake downloads and compiles nothing.
        (self.proofs_folder / ".lake").mkdir()
        (self.proofs_folder / LEAN_PACKAGES).symlink_to((PROOFS_FOLDER / LEAN_PACKAGES).resolve())
        self.library_folder = folder / "library"
        for folder_name in ("src", "include"):
            shutil.copytree(Path(LIBRARY_FOLDER) / folder_name, self.library_folder / folder_name)

    def modules_needed_by(self, module):
        needed_modules = set()
        waiting_modules = [module]
        while waiting_modules:
            needed_module = waiting_modules.pop()
            if needed_module not in needed_modules:
                needed_modules.add(needed_module)
                waiting_modules += check_proofs.modules_required(
                    self.proofs_folder / check_proofs.module_file(needed_module))
        return needed_modules


@NEEDS_THE_TOOLS
class ChangedCodeWithRocqTests(CopiedProofs):
    """Mistakes put in the C, or nothing: Rocq must refuse the first and accept the second."""

    def record_digests(self):
        """The digests of the changed sources: the proof itself must refuse them."""
        digests_file = self.proofs_folder / "c" / "translated-sources.sha256"
        names = [line.split()[1] for line in digests_file.read_text().splitlines()]
        lines = []
        for name in names:
            digest = hashlib.sha256((self.library_folder / name).read_bytes()).hexdigest()
            lines.append(f"{digest}  {name}\n")
        digests_file.write_text("".join(lines))

    def check_c(self):
        return check_proofs.check_c(self.proofs_folder, self.library_folder, self.build_folder, RUNNER)

    def keep_the_proof(self, module):
        """Leaves one proof of the C and what it rests on: the others say nothing of the change."""
        theorems = check_proofs.read_theorems(self.proofs_folder)
        needed_modules = self.modules_needed_by(module)
        theorems["c"]["proofs"] = [name for name in theorems["c"]["proofs"] if name in needed_modules]
        theorems["c"]["theorems"] = []
        theorems["c"]["joined_by"] = []
        (self.proofs_folder / "theorems.json").write_text(json.dumps(theorems))

    def assert_the_c_is_refused_by(self, module):
        """The proof `module` fails on the changed source, and those it rests on do not."""
        self.record_digests()
        self.keep_the_proof(module)
        with self.assertRaisesRegex(check_proofs.CheckError, f"proofs/{module}.v\n"):
            self.check_c()

    def test_inverse_a_byte_of_seven_bits_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "indexes.h",
                     "#define SHRINCS_INDEX_BITS_PER_BYTE 8u", "#define SHRINCS_INDEX_BITS_PER_BYTE 7u")
        self.assert_the_c_is_refused_by("VerifBase2b")

    def test_inverse_a_read_past_the_end_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "indexes.h",
                     "next_byte < byte_count ? bytes[next_byte] : 0u", "next_byte <= byte_count ? bytes[next_byte] : 0u")
        self.assert_the_c_is_refused_by("VerifBase2b")

    def test_inverse_a_checksum_index_in_the_wrong_slot_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "indexes.h",
                     "indexes[SHRINCS_WOTS_TW_CHAIN_COUNT - 1u - position_from_end]",
                     "indexes[SHRINCS_WOTS_TW_CHAIN_COUNT - 2u - position_from_end]")
        self.assert_the_c_is_refused_by("VerifChecksums")

    def test_inverse_a_wrong_rotation_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "sha256_portable.h",
                     "shrincs_rotate_right(word, 25u)", "shrincs_rotate_right(word, 26u)")
        self.assert_the_c_is_refused_by("VerifSha256Words")

    def test_inverse_a_wrong_round_constant_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "sha256_portable.h", "0x428a2f98u", "0x428a2f99u")
        self.assert_the_c_is_refused_by("VerifConstants")

    def test_inverse_a_word_of_the_schedule_taken_one_too_far_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "sha256_portable.h",
                     "shrincs_next_word(ring[5], ring[6], ring[14], ring[3])",
                     "shrincs_next_word(ring[5], ring[6], ring[15], ring[3])")
        self.assert_the_c_is_refused_by("VerifSha256Blocks")

    def test_inverse_a_block_taken_as_full_one_byte_too_soon_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "sha256_stream.h",
                     "if (stream->pending_length_bytes < SHRINCS_SHA256_BLOCK_SIZE_BYTES) {",
                     "if (stream->pending_length_bytes < SHRINCS_SHA256_BLOCK_SIZE_BYTES - 1u) {")
        self.assert_the_c_is_refused_by("VerifStream")

    def test_inverse_a_length_counted_in_bytes_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "sha256_stream.h",
                     "#define SHRINCS_BITS_PER_BYTE 8u", "#define SHRINCS_BITS_PER_BYTE 1u")
        self.assert_the_c_is_refused_by("VerifDigest")

    def test_inverse_lanes_that_take_the_same_block_in_the_c_break_their_proof(self):
        replace_once(self.library_folder / "src" / "engine.h",
                     "&blocks[lane], &blocks[lane + 1u]);", "&blocks[lane], &blocks[lane]);")
        self.assert_the_c_is_refused_by("VerifEngine")

    def test_inverse_a_wrong_type_of_address_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "address.h",
                     "shrincs_address_write(address, prefix, SHRINCS_ADDRESS_WOTS_C_GRIND, 0, 0, 0);",
                     "shrincs_address_write(address, prefix, SHRINCS_ADDRESS_WOTS_C_HASH, 0, 0, 0);")
        self.assert_the_c_is_refused_by("VerifAddresses")

    def test_inverse_two_last_blocks_left_out_in_the_c_break_their_proof(self):
        replace_once(self.library_folder / "src" / "engine.h",
                     "if (remainder == 3u || remainder == 2u) {", "if (remainder == 3u) {")
        self.assert_the_c_is_refused_by("VerifBlocks")

    def test_inverse_two_children_exchanged_in_the_c_break_their_proof(self):
        replace_once(self.library_folder / "src" / "tweakable.h",
                     "shrincs_h_block(&block, address, left, right);", "shrincs_h_block(&block, address, right, left);")
        self.assert_the_c_is_refused_by("VerifTweakable")

    def test_inverse_a_root_left_out_of_the_digest_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "message_digest.h",
                     "parts[2].bytes = key->root;",
                     "parts[2].bytes = key->public_seed;")
        self.assert_the_c_is_refused_by("VerifMessageDigest")

    def test_inverse_a_chain_that_forgets_its_place_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "chains.h",
                     "sorted->positions[slot] = (uint8_t)position;",
                     "sorted->positions[slot] = (uint8_t)slot;")
        self.assert_the_c_is_refused_by("VerifChains")

    def test_inverse_a_chain_that_hashes_the_same_step_again_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "chains.h",
                     "(uint32_t)sorted->start_indexes[i] + relative_step + 1u;",
                     "(uint32_t)sorted->start_indexes[i] + relative_step;")
        self.assert_the_c_is_refused_by("VerifChainWalk")

    def test_inverse_one_step_too_many_to_the_end_of_a_chain_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "wots.h",
                     "(uint8_t)(last_index - start_indexes[i]);",
                     "(uint8_t)(last_index + 1u - start_indexes[i]);")
        self.assert_the_c_is_refused_by("VerifWotsC")

    def test_inverse_two_children_taken_on_the_wrong_side_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "trees.h",
                     "shrincs_parent_hash(hashes, parent_node, &parent, node, sibling, ancestor_index);",
                     "shrincs_parent_hash(hashes, parent_node, &parent, node, sibling, ancestor_index + 1u);")
        self.assert_the_c_is_refused_by("VerifTrees")

    def test_inverse_a_leaf_index_accepted_one_too_far_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "signature.h",
                     "value < ((uint32_t)1 << leaf_depth);",
                     "value <= ((uint32_t)1 << leaf_depth);")
        self.assert_the_c_is_refused_by("VerifSignature")

    def test_inverse_a_root_compared_on_eight_bytes_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "verify.h",
                     "memcmp(root, stateful_root, SHRINCS_HASH_SIZE_BYTES) != 0",
                     "memcmp(root, stateful_root, 8u) != 0")
        self.assert_the_c_is_refused_by("VerifVerify")

    def test_inverse_a_public_key_longer_than_it_is_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "verify.h",
                     "if (public_key_length != SHRINCS_PUBLIC_KEY_SIZE_BYTES) {",
                     "if (public_key_length < SHRINCS_PUBLIC_KEY_SIZE_BYTES) {")
        self.assert_the_c_is_refused_by("VerifShrincsVerify")

    def test_inverse_a_node_of_the_hypertree_addressed_as_one_of_fors_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "address.h",
                     "shrincs_address_write(address, tree, SHRINCS_ADDRESS_XMSS_TREE, 0, node_height, node_index);",
                     "shrincs_address_write(address, tree, SHRINCS_ADDRESS_FORS_TREE, 0, node_height, node_index);")
        self.assert_the_c_is_refused_by("VerifStatelessAddresses")

    def test_inverse_a_key_hashed_under_the_address_of_a_chain_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "wots.h",
                     "shrincs_address_write_wots_tw_public_key(&public_key_address, tree, keypair_index);",
                     "shrincs_address_write_wots_tw_hash(&public_key_address, tree, keypair_index, 0);")
        self.assert_the_c_is_refused_by("VerifWotsTw")

    def test_inverse_a_side_read_one_level_too_high_in_the_c_breaks_its_proof(self):
        parent_hash = "shrincs_parent_hash(hashes, parent_node, &parent, node, sibling, keypair_index >> "
        replace_once(self.library_folder / "src" / "trees.h", parent_hash + "level);", parent_hash + "parent_height);")
        self.assert_the_c_is_refused_by("VerifXmss")

    def test_inverse_a_tree_above_found_one_bit_too_low_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "verify.h",
                     "tree_index >>= SHRINCS_SPHX_XMSS_HEIGHT;",
                     "tree_index >>= SHRINCS_SPHX_XMSS_HEIGHT - 1u;")
        self.assert_the_c_is_refused_by("VerifHypertree")

    def test_inverse_a_leaf_index_not_reduced_to_its_tree_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "message_digest.h",
                     "leaf_index % ((uint64_t)1 << SHRINCS_SPHX_XMSS_HEIGHT)",
                     "leaf_index % ((uint64_t)1 << SHRINCS_SPHX_TREE_INDEX_BITS)")
        self.assert_the_c_is_refused_by("VerifStatelessDigest")

    def test_inverse_a_fors_path_read_from_its_second_node_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "trees.h",
                     ".authentication_path[SHRINCS_HASH_SIZE_BYTES * level]",
                     ".authentication_path[SHRINCS_HASH_SIZE_BYTES * (level + 1u)]")
        self.assert_the_c_is_refused_by("VerifFors")

    def test_inverse_a_fors_path_one_node_too_short_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "signature.h",
                     "cursor += SHRINCS_HASH_SIZE_BYTES * SHRINCS_SPHX_FORS_HEIGHT;",
                     "cursor += SHRINCS_HASH_SIZE_BYTES * (SHRINCS_SPHX_FORS_HEIGHT - 1u);")
        self.assert_the_c_is_refused_by("VerifStatelessSignature")

    def test_inverse_a_stateless_root_compared_on_eight_bytes_in_the_c_breaks_its_proof(self):
        replace_once(self.library_folder / "src" / "verify.h",
                     "memcmp(root, stateless_root, SHRINCS_HASH_SIZE_BYTES) != 0",
                     "memcmp(root, stateless_root, 8u) != 0")
        self.assert_the_c_is_refused_by("VerifVerifyStateless")

    def test_inverse_a_message_not_bound_to_the_other_root_in_the_c_breaks_its_proof(self):
        binding = "shrincs_bound_message_init(&bound, context, context_length, &public_key["
        replace_once(self.library_folder / "src" / "verify.h", binding + "SHRINCS_STATEFUL_ROOT_OFFSET], message,",
                     binding + "SHRINCS_STATELESS_ROOT_OFFSET], message,")
        self.assert_the_c_is_refused_by("VerifShrincsVerify")

    # Mistakes that can keep a loop from stopping: the proofs that the C ends must refuse them all.

    def test_inverse_a_loop_that_does_not_count_in_the_c_breaks_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "big_endian.h",
                     "for (unsigned i = 0; i < 8u; i++) {", "for (unsigned i = 0; i < 8u;) {")
        self.assert_the_c_is_refused_by("EndsVerify")

    def test_inverse_a_counter_put_back_to_zero_in_the_c_breaks_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "chains.h",
                     "walking_counts[step]++;", "walking_counts[step]++;\n            step = 0;")
        self.assert_the_c_is_refused_by("EndsVerify")

    def test_inverse_blocks_counted_by_zero_in_the_c_break_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "engine.h", "done += SHRINCS_MAX_LANES) {", "done += 0u) {")
        self.assert_the_c_is_refused_by("EndsBlocks")

    def test_inverse_lanes_counted_by_zero_in_the_c_break_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "engine.h", "lane += 2u) {", "lane += 0u) {")
        self.assert_the_c_is_refused_by("EndsChains")

    def test_inverse_bytes_of_no_bit_in_the_c_break_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "indexes.h",
                     "#define SHRINCS_INDEX_BITS_PER_BYTE 8u", "#define SHRINCS_INDEX_BITS_PER_BYTE 0u")
        self.assert_the_c_is_refused_by("EndsChains")

    def test_inverse_nearly_every_block_asked_for_in_the_c_breaks_the_proof_that_it_ends(self):
        # The loop that hashes them is right: it is the call that makes it start again from zero.
        call = "shrincs_hash_blocks(hashes, blocks, {}, nodes);\n    for"
        replace_once(self.library_folder / "src" / "trees.h", call.format("SHRINCS_SPHX_FORS_COUNT"),
                     call.format("(size_t)0 - 1u"))
        self.assert_the_c_is_refused_by("EndsVerify")

    def test_neutral_a_wrong_answer_in_the_c_changes_nothing_to_the_proof_that_it_ends(self):
        replace_once(self.library_folder / "src" / "verify.h",
                     "memcmp(root, stateful_root, SHRINCS_HASH_SIZE_BYTES) != 0", "memcmp(root, stateful_root, 8u) != 0")
        self.record_digests()
        self.keep_the_proof("Returns")
        # Every proof passes: it is the list of the statements, which was emptied, that is refused after them.
        with self.assertRaisesRegex(check_proofs.CheckError, "^c.txt: the theorems do not say what it records"):
            self.check_c()

    def check_the_steps_of_compcert(self):
        """Compiles what the theorems about CompCert's own steps rest on, then these, and asks for their axioms."""
        digests_file = self.proofs_folder / "statements" / "defining-files.sha256"
        digest = hashlib.sha256((self.proofs_folder / "c" / "proofs" / "Ends.v").read_bytes()).hexdigest()
        digests_file.write_text(re.sub(r"\S+  c/proofs/Ends.v\n", f"{digest}  c/proofs/Ends.v\n", digests_file.read_text()))
        self.keep_the_proof("Returns")
        # Every proof passes: it is the list of the statements, which was emptied, that is refused after them.
        with self.assertRaisesRegex(check_proofs.CheckError, "^c.txt: the theorems do not say what it records"):
            self.check_c()
        return check_proofs.check_steps_of_compcert(self.proofs_folder, self.build_folder, RUNNER)

    def test_passing_the_steps_of_the_end_are_those_of_compcert(self):
        proved_statements = self.check_the_steps_of_compcert()
        for statement, axioms in proved_statements:
            self.assertEqual(sorted(axioms), sorted(statement["allowed_axioms"]), statement["theorem"])

    def test_breaking_a_rule_of_the_c_left_out_of_the_steps_is_refused(self):
        """No proof about the library needs the rule of `goto`, which it never uses: only CompCert shows it missing."""
        replace_once(self.proofs_folder / "c" / "proofs" / "Ends.v",
                     "  | where_goto : forall f label k e le m found k',\n"
                     "      find_label label (fn_body f) (call_cont k) = Some (found, k') ->\n"
                     "      step_where outside ge (State f (Sgoto label) k e le m) (State f found k' e le m)\n", "")
        with self.assertRaisesRegex(check_proofs.CheckError, "proofs/CompCertSteps.v\n"):
            self.check_the_steps_of_compcert()

    def check_the_equality_in_rocq(self):
        """Compiles the specification that the C is proved against, as the replay of the C does, and the equality."""
        name = "c/proofs/SpecificationStateful.v"
        digests_file = self.proofs_folder / "statements" / "defining-files.sha256"
        digest = hashlib.sha256((self.proofs_folder / name).read_bytes()).hexdigest()
        digests_file.write_text(re.sub(rf"\S+  {name}\n", f"{digest}  {name}\n", digests_file.read_text()))
        rocq_folder = self.build_folder / "rocq"
        (rocq_folder / "translation").mkdir(parents=True)
        shutil.copytree(self.proofs_folder / "c" / "proofs", rocq_folder / "proofs",
                        ignore=check_proofs.ONLY_ROCQ_SOURCES)
        needed_modules = self.modules_needed_by("SameVerify")
        for module in check_proofs.read_theorems(self.proofs_folder)["c"]["proofs"]:
            if module in needed_modules:
                check_proofs.run(
                    [*RUNNER, "coqc", "-Q", "proofs", check_proofs.ROCQ_LIBRARY, f"proofs/{module}.v"], rocq_folder)
        return check_proofs.check_equality_in_rocq(self.proofs_folder, self.build_folder, RUNNER)

    def test_passing_the_specification_read_in_the_c_proofs_is_the_one_of_lean(self):
        proved_statements = self.check_the_equality_in_rocq()
        self.assertEqual([axioms for _, axioms in proved_statements], [["definitional UIP"]])

    def test_inverse_two_children_exchanged_in_the_c_specification_break_the_equality(self):
        replace_once(self.proofs_folder / "c" / "proofs" / "SpecificationStateful.v",
                     "if ancestor_index mod 2 =? 0 then", "if ancestor_index mod 2 =? 1 then")
        with self.assertRaisesRegex(check_proofs.CheckError, "SameVerify.v\n"):
            self.check_the_equality_in_rocq()

    def test_neutral_the_copy_without_a_change_is_proved(self):
        proved_functions = [statement["function"] for statement, _ in self.check_c()]
        statements = json.loads((PROOFS_FOLDER / "theorems.json").read_text())["c"]["theorems"]
        self.assertEqual(proved_functions, [statement["function"] for statement in statements])


@NEEDS_THE_TOOLS
class ChangedCodeWithLeanTests(CopiedProofs):
    """Mistakes put in the translation of the Rust, and in the text that Rocq reads."""

    def assert_the_rust_is_refused_by(self, module, before, after):
        """The proof `module` fails once the translation says `after` where it said `before`."""
        replace_once(self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean", before, after)
        with self.assertRaisesRegex(check_proofs.CheckError, f"{module}.lean"):
            check_proofs.run([*RUNNER, "lake", "build", f"ShrincsProofs.Rust.{module}"], self.proofs_folder)

    def assert_the_key_is_refused_by(self, module, before, after):
        """The steps of a public key are written again in KeySteps.lean. A mistake in the translation alone is refused by the
        proof that the crate runs these steps, and the same mistake in both by the proof `module` of what they compute."""
        self.assert_the_rust_is_refused_by("EngineKeys", before, after)
        replace_once(self.proofs_folder / "ShrincsProofs" / "Rust" / "KeySteps.lean", before, after)
        with self.assertRaisesRegex(check_proofs.CheckError, f"{module}.lean"):
            check_proofs.run([*RUNNER, "lake", "build", f"ShrincsProofs.Rust.{module}"], self.proofs_folder)

    def assert_the_formula_is_refused_by(self, module, before, after):
        """The proof `module` fails once the number of compressions is said to be `after` where it was `before`."""
        replace_once(self.proofs_folder / "ShrincsProofs" / "Spec" / "Compressions.lean", before, after)
        with self.assertRaisesRegex(check_proofs.CheckError, f"{module}.lean"):
            check_proofs.run([*RUNNER, "lake", "build", f"ShrincsProofs.Rust.{module}"], self.proofs_folder)

    def test_inverse_a_wrong_constant_sum_in_the_rust_breaks_its_proof(self):
        translation = self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean"
        replace_once(translation, "def params.WOTS_C_CONSTANT_SUM : Std.U32 := 240#u32",
                     "def params.WOTS_C_CONSTANT_SUM : Std.U32 := 241#u32")
        with self.assertRaisesRegex(check_proofs.CheckError, "Checksums.lean"):
            check_proofs.run([*RUNNER, "lake", "build"], self.proofs_folder)

    def test_inverse_a_wrong_byte_width_in_the_rust_breaks_its_proof(self):
        translation = self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean"
        replace_once(translation, "def indexes.BITS_PER_BYTE : Std.U32 := 8#u32",
                     "def indexes.BITS_PER_BYTE : Std.U32 := 7#u32")
        with self.assertRaisesRegex(check_proofs.CheckError, "Base2b.lean|Checksums.lean"):
            check_proofs.run([*RUNNER, "lake", "build"], self.proofs_folder)

    def test_inverse_a_wrong_rotation_in_the_rust_breaks_its_proof(self):
        translation = self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean"
        replace_once(translation, "core.num.U32.rotate_right word 19#u32", "core.num.U32.rotate_right word 20#u32")
        with self.assertRaisesRegex(check_proofs.CheckError, "Sha256.lean"):
            check_proofs.run([*RUNNER, "lake", "build"], self.proofs_folder)

    def test_inverse_a_wrong_round_constant_in_the_rust_breaks_its_proof(self):
        translation = self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean"
        replace_once(translation, "1116352408#u32", "1116352409#u32")
        with self.assertRaisesRegex(check_proofs.CheckError, "Sha256.lean"):
            check_proofs.run([*RUNNER, "lake", "build"], self.proofs_folder)

    def test_inverse_a_wrong_padding_byte_in_the_rust_breaks_its_proof(self):
        translation = self.proofs_folder / "ShrincsProofs" / "Rust" / "Extracted" / "Crate.lean"
        replace_once(translation, "def sha256_stream.PADDING_START_BYTE : Std.U8 := 128#u8",
                     "def sha256_stream.PADDING_START_BYTE : Std.U8 := 129#u8")
        with self.assertRaisesRegex(check_proofs.CheckError, "Sha256Stream.lean"):
            check_proofs.run([*RUNNER, "lake", "build", "ShrincsProofs.Rust.Sha256Stream"], self.proofs_folder)

    def test_inverse_a_wrong_type_of_address_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Addresses",
                                           "address.Address.pack address_prefix address.AddressType.WotsCGrind",
                                           "address.Address.pack address_prefix address.AddressType.WotsCHash")

    def test_inverse_a_right_child_read_as_the_left_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("TweakableHashes",
                                           "tweakable.copy_into block1 params.ADDRESS_SIZE_BYTES s1\n"
                                           "  let i ← params.ADDRESS_SIZE_BYTES + params.HASH_SIZE_BYTES\n"
                                           "  let s2 ← lift (Array.to_slice right)",
                                           "tweakable.copy_into block1 params.ADDRESS_SIZE_BYTES s1\n"
                                           "  let i ← params.ADDRESS_SIZE_BYTES + params.HASH_SIZE_BYTES\n"
                                           "  let s2 ← lift (Array.to_slice left)")

    def test_inverse_a_message_of_another_domain_in_the_rust_breaks_its_proof(self):
        domain_byte = "def message_digest.PURE_SIGNATURE_DOMAIN_BYTE : Std.U8 := "
        self.assert_the_rust_is_refused_by("MessageDigest", domain_byte + "0#u8", domain_byte + "1#u8")

    def test_inverse_a_chain_that_hashes_the_same_step_again_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Chains", "let next_hash_index ← i3 + 1#u32",
                                           "let next_hash_index ← i3 + 0#u32")

    def test_inverse_a_key_hashed_under_the_address_of_its_counter_in_the_rust_breaks_its_proof(self):
        self.assert_the_key_is_refused_by("WotsC", "let public_key_address ← address.Address.wots_c_public_key leaf",
                                          "let public_key_address ← address.Address.wots_c_grind leaf")

    def test_inverse_a_climb_that_skips_an_ancestor_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Fxmss", "let i1 ← ancestor_index >>> 1#i32",
                                           "let i1 ← ancestor_index >>> 2#i32")

    def test_inverse_a_leaf_index_accepted_one_too_far_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Signature", "ok (leaf_index < i)",
                                           "ok (leaf_index <= i)")

    def test_inverse_the_root_of_the_other_path_accepted_in_the_rust_breaks_its_proof(self):
        comparison = "core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 root\n        public_key."
        self.assert_the_rust_is_refused_by("Verify", comparison + "stateful_root", comparison + "stateless_root")

    def test_inverse_a_key_addressed_as_one_of_its_chains_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("StatelessAddresses",
                                           "address.Address.pack address_prefix address.AddressType.WotsTwPublicKey",
                                           "address.Address.pack address_prefix address.AddressType.WotsTwHash")

    def test_inverse_a_leaf_index_not_reduced_to_its_tree_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("StatelessDigest", "let i7 ← leaf_index % i6", "let i7 ← leaf_index % i4")

    def test_inverse_a_key_hashed_under_the_address_of_a_chain_in_the_rust_breaks_its_proof(self):
        key_pair = "key_pair.tree key_pair.keypair_index"
        self.assert_the_key_is_refused_by("WotsTw", f"address.Address.wots_tw_public_key {key_pair}",
                                          f"address.Address.wots_tw_hash {key_pair} 0#u32")

    def test_inverse_a_side_read_one_level_too_high_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Xmss", "let i1 ← keypair_index >>> level",
                                           "let i1 ← keypair_index >>> parent_height")

    def test_inverse_a_fors_path_read_from_its_preimage_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Fors", "let i1 ← i + 1#usize\n  let place_in_tree",
                                           "let i1 ← i + 0#usize\n  let place_in_tree")

    def test_inverse_a_tree_above_found_one_bit_too_low_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("Hypertree", "let tree_index1 ← tree_index >>> params.SPHX_XMSS_HEIGHT",
                                           "let tree_index1 ← tree_index >>> 8#u32")

    def test_inverse_layers_that_start_with_the_fors_signature_in_the_rust_break_their_proof(self):
        self.assert_the_rust_is_refused_by("StatelessSignature", "{ start := layers_offset, «end» := i2 }",
                                           "{ start := fors_offset, «end» := i2 }")

    def test_inverse_a_message_not_bound_to_the_other_root_in_the_rust_breaks_its_proof(self):
        binding = "message_digest.BoundMessage.new c public_key1."
        self.assert_the_rust_is_refused_by("VerifyEvery", binding + "stateful_root", binding + "stateless_root")

    def test_inverse_the_root_of_the_path_with_state_accepted_without_state_in_the_rust_breaks_its_proof(self):
        comparison = "core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 root\n      public_key."
        self.assert_the_rust_is_refused_by("VerifyEvery", comparison + "stateless_root", comparison + "stateful_root")

    def test_inverse_the_longest_message_called_too_long_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("VerifyEvery", "ok (length_bytes > i)", "ok (length_bytes >= i)")

    def test_inverse_a_signature_without_state_told_as_one_with_state_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("VerifyEvery", "verify.verdict verify.SignatureKind.Stateless refusal",
                                           "verify.verdict (verify.SignatureKind.Stateful 0#u8) refusal")

    def test_inverse_a_wrong_leaf_height_told_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("VerifyEvery", "(verify.SignatureKind.Stateful ss.leaf.height)",
                                           "(verify.SignatureKind.Stateful 0#u8)")

    def test_inverse_a_message_given_as_the_context_by_verify_in_the_rust_breaks_its_proof(self):
        call = "verify.verify_with_engine se message signature"
        self.assert_the_rust_is_refused_by("VerifyDefault", f"{call} context public_key", f"{call} message public_key")

    def test_inverse_a_block_of_a_chain_or_a_node_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        before = "let self1 ← engine.HashEngine.count self {}#usize\n  let start_state1"
        self.assert_the_rust_is_refused_by("EngineCounts", before.format(1), before.format(0))

    def test_inverse_a_block_of_a_long_message_counted_twice_in_the_rust_breaks_its_proof(self):
        before = "compress_block state block\n      let self1 ← engine.HashEngine.count self {}#usize"
        self.assert_the_rust_is_refused_by("PortableEngineCounts", before.format(1), before.format(2))

    def test_inverse_blocks_hashed_together_counted_as_one_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("PortableEngineCounts", "let self1 ← engine.HashEngine.count self i\n",
                                           "let self1 ← engine.HashEngine.count self 1#usize\n")

    def test_inverse_the_block_of_the_seed_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("StreamCounts", "ok { hashing := hashing1, seeded_state }",
                                           "ok { hashing, seeded_state }")

    def test_inverse_the_last_block_of_a_stream_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("StreamCounts", "let a ← sha256_stream.state_to_digest self1.state\n"
                                           "  ok (a, hashing1)", "let a ← sha256_stream.state_to_digest self1.state\n"
                                           "  ok (a, hashing)")

    def test_inverse_a_count_told_as_zero_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("VerifyCounts", "{ kind, compressions := i }",
                                           "{ kind, compressions := 0#u64 }")

    def test_inverse_a_count_that_starts_at_one_in_the_rust_breaks_its_proof(self):
        self.assert_the_rust_is_refused_by("VerifyEvery", "ok { engine := sha256_engine, compressions := 0#u64 }",
                                           "ok { engine := sha256_engine, compressions := 1#u64 }")

    def test_inverse_a_formula_with_one_level_too_many_is_refused_by_the_proof(self):
        self.assert_the_formula_is_refused_by("VerifyEvery", "statefulBlocks (fxmssHeight - indicator)",
                                              "statefulBlocks (fxmssHeight - indicator + 1)")

    def test_inverse_a_formula_that_follows_another_leaf_of_the_hypertree_is_refused_by_the_proof(self):
        self.assert_the_formula_is_refused_by("SignatureCounts", "(treeIndex % 2 ^ xmssTreeHeight)",
                                              "(treeIndex / 2 ^ xmssTreeHeight)")

    def axioms_of_base_2b(self):
        check_proofs.run([*RUNNER, "lake", "build", "ShrincsProofs.Rust.Base2b"], self.proofs_folder)
        allowed_axioms = check_proofs.read_theorems(self.proofs_folder)["rust"]["allowed_axioms"]
        statements = {"modules": ["ShrincsProofs.Rust.Base2b"], "allowed_axioms": allowed_axioms,
                      "theorems": [{"theorem": "ShrincsProofs.Rust.Base2b.base_2b_spec"}]}
        return check_proofs.axioms_lean_gives(self.proofs_folder, statements, self.build_folder, RUNNER)

    def test_passing_the_axioms_of_a_theorem_are_asked_to_lean(self):
        [(_, axioms)] = self.axioms_of_base_2b()
        self.assertEqual(sorted(axioms), ["Classical.choice", "Quot.sound", "propext"])

    def test_breaking_an_axiom_that_no_word_shows_is_refused_by_its_name(self):
        """It is added by a command: the search for the words that leave a proof open does not see it."""
        proof = self.proofs_folder / "ShrincsProofs" / "Rust" / "Base2b.lean"
        replace_once(proof, "namespace ShrincsProofs.Rust.Base2b\n",
                     "run_cmd Lean.Elab.Command.liftCoreM do\n"
                     "  Lean.addDecl (.axiomDecl ⟨⟨`one_too_many, [], Lean.mkConst ``True⟩, false⟩)\n\n"
                     "namespace ShrincsProofs.Rust.Base2b\n")
        replace_once(proof, "  unfold indexes.base_2b\n", "  have _ := one_too_many\n  unfold indexes.base_2b\n")
        check_proofs.check_texts([proof], "lean")
        with self.assertRaisesRegex(check_proofs.CheckError, "base_2b_spec: rests on one_too_many$"):
            self.axioms_of_base_2b()

    def test_inverse_a_word_turned_one_bit_too_far_in_the_text_that_rocq_reads_breaks_its_equality(self):
        replace_once(self.proofs_folder / "ShrincsProofs" / "Export" / "Specification.lean",
                     "(rotateRight x 22)", "(rotateRight x 23)")
        with self.assertRaisesRegex(check_proofs.CheckError, "Export/Same.lean"):
            check_proofs.run([*RUNNER, "lake", "build", "ShrincsProofs.Export.Same"], self.proofs_folder)


if __name__ == "__main__":
    unittest.main()
