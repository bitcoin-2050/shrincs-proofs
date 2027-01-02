# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Tests of the proofs of the engines on the instructions of a processor: the folders of engines/, and the mistakes that
their proofs must refuse.

The name of a test starts with what it proves: passing, breaking, neutral, inverse, derived. Those that need Lean are
skipped unless SHRINCS_LIBRARY is set, as in test_check_proofs.py:

    python3 -m unittest discover tests -p test_engines.py
"""

import hashlib
import re
import shutil
import tempfile
import unittest
from pathlib import Path

import test_check_proofs
from test_check_proofs import NEEDS_THE_TOOLS, PROOFS_FOLDER, RUNNER, check_proofs, replace_once

ENGINES = check_proofs.engines_proved(PROOFS_FOLDER)
X86_SHA_NI, X86_AVX2, ARM_SHA2 = "x86-sha-ni", "x86-avx2", "arm-sha2"
# Where a folder put together has them.
INSTRUCTIONS = "ShrincsProofs/Spec/Instructions/X86.lean"
AVX2_INSTRUCTIONS = "ShrincsProofs/Spec/Instructions/Avx2.lean"
LEFT_TO_DEFINE = "ShrincsProofs/Rust/Extracted/FunsExternal.lean"
SHARED_DEFINITIONS = "ShrincsProofs/Rust/StandardLibrary.lean"
TRANSLATION = "ShrincsProofs/Rust/Extracted/Funs.lean"
VERDICT = "ShrincsProofs.Rust.VerifyEvery.verify_signature_spec"
# A function of `core::arch` that the translation of the AVX2 engine leaves to define. The two that are not asked about
# give no number: the copy of a register, and what empties them all.
AVX2_FUNCTION = re.compile(r"^def core\.core_arch\.\w+\.\w+\.(_mm256_\w+)", re.MULTILINE)
GIVES_NO_NUMBER = {"_mm256_zeroall"}
SOURCE_OF_A_FUNCTION = re.compile(r"Source: '(src/[^']+)'")


def verdict_of(statements_file):
    """What the theorem of the verdict says, whatever the module that holds the translation."""
    statement = statements_file.read_text().split(f"theorem {VERDICT} :\n")[1].split("\ntheorem ")[0].strip()
    return re.sub(r"ShrincsProofs\.Rust\.Extracted\.\w+", "the translation", statement)


class BuildTests(unittest.TestCase):
    """A copy of this repository, and in it the folder of a build, put together: no prover is called."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        folder = Path(temporary_folder.name).resolve()
        self.proofs_folder, self.build_folder = folder / "proofs", folder / "build"
        self.build_folder.mkdir()
        not_copied = shutil.ignore_patterns(".git", ".lake", "_build", "__pycache__", "reproduce-results")
        shutil.copytree(PROOFS_FOLDER, self.proofs_folder, ignore=not_copied)
        self.engine_folder = self.proofs_folder / "engines" / X86_SHA_NI

    def put_together(self, engine=X86_SHA_NI):
        return check_proofs.put_build_together(self.proofs_folder, engine, self.build_folder)

    def written_by_aeneas(self, build):
        """The files that Aeneas would write, if the crate and the proofs agree."""
        output_folder = self.build_folder / "translation"
        output_folder.mkdir()
        for name in check_proofs.read_theorems(build)["rust"]["translated_files"]:
            shutil.copyfile(build / check_proofs.RUST_TRANSLATION_FOLDER / name, output_folder / name)
        return output_folder

    def digests_of(self, folder):
        return {file: hashlib.sha256(file.read_bytes()).hexdigest() for file in folder.rglob("*") if file.is_file()}


class EngineFoldersTests(BuildTests):
    def test_passing_each_build_says_what_it_records_about_the_files_it_lists(self):
        for engine in ENGINES:
            build = self.put_together(engine)
            specification = check_proofs.check_specification(build)
            recorded = (build / "statements" / "rust.txt").read_text()
            check_proofs.check_statements(build, "rust", recorded, self.build_folder, specification)

    def test_passing_the_translation_that_the_proofs_read_is_accepted(self):
        build = self.put_together()
        check_proofs.compare_translation(build, self.written_by_aeneas(build))

    def test_breaking_a_changed_definition_of_an_instruction_is_refused(self):
        replace_once(self.engine_folder / INSTRUCTIONS, "(w0 + smallSigma0 w1)", "(w0 + smallSigma1 w1)")
        with self.assertRaisesRegex(check_proofs.CheckError, f"^{INSTRUCTIONS}: changed since"):
            check_proofs.check_specification(self.put_together())

    def test_breaking_a_changed_function_left_to_define_is_refused(self):
        replace_once(self.engine_folder / LEFT_TO_DEFINE, "ok (X86.paddd a b)", "ok (X86.paddd b a)")
        with self.assertRaisesRegex(check_proofs.CheckError, f"^{LEFT_TO_DEFINE}: changed since"):
            check_proofs.check_specification(self.put_together())

    def test_breaking_definitions_of_instructions_out_of_the_list_are_refused(self):
        digests_file = self.engine_folder / "statements" / "defining-files.sha256"
        lines = digests_file.read_text().splitlines(keepends=True)
        digests_file.write_text("".join(line for line in lines if not line.endswith(f"{INSTRUCTIONS}\n")))
        with self.assertRaisesRegex(check_proofs.CheckError, f"rests on {INSTRUCTIONS}, which is not in it"):
            check_proofs.check_specification(self.put_together())

    def test_breaking_another_translation_is_refused(self):
        build = self.put_together()
        output_folder = self.written_by_aeneas(build)
        replace_once(output_folder / "Funs.lean", "SCHEDULE_EXTENSION_GROUPS : Std.Usize := 12#usize",
                     "SCHEDULE_EXTENSION_GROUPS : Std.Usize := 11#usize")
        with self.assertRaisesRegex(check_proofs.CheckError, "^Funs.lean: not what Aeneas writes"):
            check_proofs.compare_translation(build, output_folder)

    def test_breaking_a_file_that_aeneas_does_not_write_any_more_is_refused(self):
        build = self.put_together()
        output_folder = self.written_by_aeneas(build)
        (output_folder / "Types.lean").unlink()
        with self.assertRaisesRegex(check_proofs.CheckError,
                                    "^Aeneas writes Funs.lean, and theorems.json lists Funs.lean, Types.lean$"):
            check_proofs.compare_translation(build, output_folder)

    def test_breaking_a_file_beside_the_translation_that_nothing_records_is_refused(self):
        build = self.put_together()
        (build / check_proofs.RUST_TRANSLATION_FOLDER / "Added.lean").write_text("")
        with self.assertRaisesRegex(check_proofs.CheckError, "^Added.lean: neither written by Aeneas nor in"):
            check_proofs.compare_translation(build, self.written_by_aeneas(build))

    def test_breaking_an_engine_without_the_answer_of_a_processor_is_refused(self):
        build = self.put_together()
        for answers_file in build.glob(check_proofs.ANSWERS_OF_PROCESSORS):
            answers_file.unlink()
        with self.assertRaisesRegex(check_proofs.CheckError, "no answer of a processor$"):
            check_proofs.check_instructions(build, RUNNER)

    def test_neutral_a_build_put_together_changes_nothing_in_the_repository(self):
        before = self.digests_of(self.proofs_folder)
        self.put_together()
        self.assertEqual(self.digests_of(self.proofs_folder), before)

    def test_neutral_the_default_build_reads_no_file_of_an_engine(self):
        shutil.rmtree(self.proofs_folder / "engines")
        check_proofs.check_specification(self.proofs_folder)
        modules = check_proofs.read_theorems(self.proofs_folder)["rust"]["modules"]
        for module in set(modules).union(*(check_proofs.modules_under(self.proofs_folder, name) for name in modules)):
            self.assertTrue((self.proofs_folder / check_proofs.module_file(module)).is_file(), module)

    def test_inverse_without_the_files_of_the_engine_the_folder_is_the_default_build(self):
        build = self.put_together()
        for file in sorted(self.engine_folder.rglob("*.lean")):
            name = file.relative_to(self.engine_folder)
            if (self.proofs_folder / name).exists():
                shutil.copyfile(self.proofs_folder / name, build / name)
            else:
                (build / name).unlink()
        for file in (self.proofs_folder / "ShrincsProofs").rglob("*.lean"):
            self.assertEqual((build / file.relative_to(self.proofs_folder)).read_bytes(), file.read_bytes())

    def test_derived_the_verdict_of_each_build_says_word_for_word_the_same(self):
        for engine in ENGINES:
            self.assertEqual(verdict_of(PROOFS_FOLDER / "engines" / engine / "statements" / "rust.txt"),
                             verdict_of(PROOFS_FOLDER / "statements" / "rust.txt"), engine)

    def test_derived_every_source_that_a_translation_names_has_its_digest(self):
        for folder in (PROOFS_FOLDER, *(PROOFS_FOLDER / "engines" / engine for engine in ENGINES)):
            translation = folder / check_proofs.RUST_TRANSLATION_FOLDER
            named = {source for file in translation.glob("*.lean")
                     for source in SOURCE_OF_A_FUNCTION.findall(file.read_text())}
            digests = (folder / "rust" / "translated-sources.sha256").read_text()
            self.assertEqual({line.split()[1] for line in digests.splitlines()}, named, folder.name)

    def test_derived_every_theorem_of_an_engine_has_its_statement_and_its_modules(self):
        for engine in ENGINES:
            build = self.put_together(engine)
            section = check_proofs.read_theorems(build)["rust"]
            recorded = (build / "statements" / "rust.txt").read_text()
            self.assertEqual(re.findall(r"^theorem (\S+) :$", recorded, re.MULTILINE),
                             [statement["theorem"] for statement in section["theorems"]])
            self.assertEqual(section["allowed_axioms"],
                             check_proofs.read_theorems(PROOFS_FOLDER)["rust"]["allowed_axioms"])
            # The files that only this build has are all read by one of its proofs.
            read = set(section["modules"]).union(*(check_proofs.modules_under(build, name)
                                                   for name in section["modules"]))
            for file in (PROOFS_FOLDER / "engines" / engine / "ShrincsProofs").rglob("*.lean"):
                name = file.relative_to(PROOFS_FOLDER / "engines" / engine).with_suffix("")
                self.assertIn(".".join(name.parts), read)

    def test_derived_a_processor_was_asked_about_each_instruction_that_the_crate_calls(self):
        called = set(re.findall(r"\(X86\.(\w+)|\bok X86\.(\w+)", (self.engine_folder / LEFT_TO_DEFINE).read_text()))
        names = {first or second for first, second in called} | {"pextrd"}
        answers = (self.engine_folder / "instructions" / "answers-x86_64.txt").read_text()
        asked = {line.split()[0] for line in answers.splitlines()}
        self.assertEqual({"setzero" if name == "zero" else name for name in names}, asked)


class EngineOverAnotherTests(BuildTests):
    """The feature `x86-avx2` turns `x86-sha-ni` on: its build has the proofs of both engines."""

    def setUp(self):
        super().setUp()
        self.avx2_folder = self.proofs_folder / "engines" / X86_AVX2

    def lean_files(self, folder):
        return {file.relative_to(folder): file.read_bytes() for file in (folder / "ShrincsProofs").rglob("*.lean")}

    def test_passing_a_build_has_its_proofs_over_those_of_the_engine_under_over_the_default_ones(self):
        expected = {**self.lean_files(self.proofs_folder), **self.lean_files(self.engine_folder),
                    **self.lean_files(self.avx2_folder)}
        self.assertEqual(self.lean_files(self.put_together(X86_AVX2)), expected)

    def test_breaking_an_instruction_changed_in_the_engine_under_is_refused_in_both_builds(self):
        replace_once(self.engine_folder / INSTRUCTIONS, "(w0 + smallSigma0 w1)", "(w0 + smallSigma1 w1)")
        for engine in (X86_SHA_NI, X86_AVX2):
            with self.assertRaisesRegex(check_proofs.CheckError, f"^{INSTRUCTIONS}: changed since"):
                check_proofs.check_specification(self.put_together(engine))

    def test_breaking_an_engine_over_one_that_has_no_folder_is_refused(self):
        replace_once(self.avx2_folder / "theorems.json", '"over_engine": "x86-sha-ni"', '"over_engine": "x86-sha"')
        with self.assertRaisesRegex(check_proofs.CheckError,
                                    "^x86-avx2: its over_engine is x86-sha, which has no folder here$"):
            self.put_together(X86_AVX2)

    def test_neutral_the_engine_under_is_put_together_without_the_one_over_it(self):
        before = self.digests_of(self.put_together(X86_SHA_NI))
        shutil.rmtree(self.avx2_folder)
        self.assertEqual(self.digests_of(self.put_together(X86_SHA_NI)), before)

    def test_inverse_without_the_name_of_the_engine_under_its_proofs_are_missing(self):
        replace_once(self.avx2_folder / "theorems.json", '    "over_engine": "x86-sha-ni",\n', "")
        missing = self.lean_files(self.engine_folder).keys() - self.lean_files(self.put_together(X86_AVX2)).keys()
        self.assertIn(Path(INSTRUCTIONS), missing)
        self.assertIn(Path("ShrincsProofs/Rust/X86Lanes.lean"), missing)

    def test_derived_only_the_proofs_come_from_the_engine_under(self):
        """Its list, its digests and its answers are about another build: none may stand for those of this one."""
        build = self.put_together(X86_AVX2)
        for name in ("theorems.json", "ShrincsProofs.lean", "rust", "statements", "instructions"):
            of_the_engine = self.avx2_folder / name
            files = [of_the_engine] if of_the_engine.is_file() else sorted(of_the_engine.iterdir())
            for file in files:
                self.assertEqual((build / file.relative_to(self.avx2_folder)).read_bytes(), file.read_bytes())
        self.assertEqual([file.name for file in build.glob(check_proofs.ANSWERS_OF_PROCESSORS)], ["answers-avx2.txt"])

    def test_derived_a_processor_was_asked_about_each_avx2_function_that_the_crate_calls(self):
        called = set(AVX2_FUNCTION.findall((self.avx2_folder / LEFT_TO_DEFINE).read_text()))
        answers = (self.avx2_folder / "instructions" / "answers-avx2.txt").read_text()
        self.assertEqual({line.split()[0] for line in answers.splitlines()}, called - GIVES_NO_NUMBER)


class EngineWithMistakes(test_check_proofs.CopiedProofs):
    """The build of one engine, put together in a copy, to put mistakes in the definitions of its instructions and in the
    translation of the code that calls them. A class for each engine says which one, and has its mistakes."""

    ENGINE = None
    INSTRUCTIONS = None
    # The module that proves what the instructions do for SHA-256, the one that compares them with a processor reads, and a
    # mistake that the processor contradicts.
    LEMMAS = None
    DEFINED_FOR_THE_CHECK = None
    NOT_THE_ANSWER = None

    def setUp(self):
        super().setUp()
        self.build = check_proofs.put_build_together(self.proofs_folder, self.ENGINE, self.build_folder)

    def build_module(self, module):
        check_proofs.run([*RUNNER, "lake", "build", f"ShrincsProofs.{module}"], self.build)

    def assert_refused_by(self, module, file, before, after):
        """The proof `module` fails once the file says `after` where it said `before`."""
        replace_once(self.build / file, before, after)
        with self.assertRaisesRegex(check_proofs.CheckError, f"{module.replace('.', '/')}.lean"):
            self.build_module(module)

    def leave_out_the_examples(self, instructions=None):
        definitions = self.build / (instructions or self.INSTRUCTIONS)
        text = definitions.read_text()
        without_examples = re.sub(r"(?ms)^/-! Examples, checked.*?(?=^end )", "", text)
        self.assertNotEqual(without_examples, text)
        definitions.write_text(without_examples)

    def assert_instruction_refused_by(self, module, before, after, instructions=None):
        """The examples beside the definitions would refuse many of these mistakes first: the proofs must do it alone."""
        self.leave_out_the_examples(instructions)
        self.assert_refused_by(module, instructions or self.INSTRUCTIONS, before, after)


class TestsOfEveryEngine:
    """What each engine must pass, whatever its instructions."""

    def test_passing_the_engine_without_a_mistake_is_proved(self):
        self.build_module("Rust.VerifyEvery")

    def test_passing_the_answers_of_the_processor_are_those_of_the_definitions(self):
        self.build_module(self.DEFINED_FOR_THE_CHECK)
        self.assertGreater(check_proofs.check_instructions(self.build, RUNNER), 0)

    def test_neutral_the_examples_beside_the_definitions_are_needed_by_no_proof(self):
        self.leave_out_the_examples()
        self.build_module(self.LEMMAS)

    def test_derived_a_wrong_definition_is_not_what_the_processor_answered(self):
        instruction, before, after = self.NOT_THE_ANSWER
        self.leave_out_the_examples()
        replace_once(self.build / self.INSTRUCTIONS, before, after)
        self.build_module(self.DEFINED_FOR_THE_CHECK)
        with self.assertRaisesRegex(check_proofs.CheckError,
                                    f"the definition and the processor differ: {instruction} "):
            check_proofs.check_instructions(self.build, RUNNER)


@NEEDS_THE_TOOLS
class X86ShaNiTests(TestsOfEveryEngine, EngineWithMistakes):
    """Mistakes in the SHA instructions of x86-64, and in the engine that calls them."""

    ENGINE = X86_SHA_NI
    INSTRUCTIONS = INSTRUCTIONS
    LEMMAS = "Spec.Instructions.X86Lemmas"
    DEFINED_FOR_THE_CHECK = "Spec.Instructions.X86"
    NOT_THE_ANSWER = ("sha256msg1", "(w0 + smallSigma0 w1)", "(w0 + smallSigma1 w1)")

    def test_breaking_a_carry_from_below_in_paddd_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(dword destination 1 + dword source 1)",
                                           "(dword destination 1 + dword source 1 + 1)")

    def test_breaking_two_operands_exchanged_in_palignr_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "((destination ++ source) >>>",
                                           "((source ++ destination) >>>")

    def test_breaking_an_order_read_backwards_in_pshufd_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS,
                                           "ofDwords (chosen 3) (chosen 2) (chosen 1) (chosen 0)",
                                           "ofDwords (chosen 0) (chosen 1) (chosen 2) (chosen 3)")

    def test_breaking_the_wrong_bits_of_the_immediate_in_pextrd_are_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS,
                                           "(source >>> ((immediate.extractLsb' 0 2).toNat * 32))",
                                           "(source >>> ((immediate.extractLsb' 1 2).toNat * 32))")

    def test_breaking_the_other_sigma_in_sha256msg1_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(w0 + smallSigma0 w1)",
                                           "(w0 + smallSigma1 w1)")

    def test_breaking_an_older_word_in_sha256msg2_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "dword source1 2 + smallSigma1 w16",
                                           "dword source1 2 + smallSigma1 w14")

    def test_breaking_one_round_alone_in_sha256rnds2_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS,
                                           "nextVariables (nextVariables start (dword xmm0 0)) (dword xmm0 1)",
                                           "nextVariables start (dword xmm0 0)")

    def test_breaking_two_sources_exchanged_in_sha256rnds2_are_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "a := dword source2 3", "a := dword source1 3")

    def test_breaking_the_lowest_word_first_in_a_register_is_refused(self):
        self.assert_instruction_refused_by("Rust.X86Lanes", "Register := ofDwords dword3 dword2 dword1 dword0",
                                           "Register := ofDwords dword0 dword1 dword2 dword3")

    def test_breaking_one_item_forgotten_after_the_chunks_is_refused(self):
        self.assert_refused_by("Rust.Chunks", SHARED_DEFINITIONS, ".from (items.val.drop (N.val * (items.val.length / N.val)))",
                               ".from (items.val.drop (N.val * (items.val.length / N.val) + 1))")

    def test_breaking_what_is_written_in_a_slice_of_one_and_lost_is_refused(self):
        self.assert_refused_by("Rust.Engine", SHARED_DEFINITIONS, "fun written => written.val.headD value)",
                               "fun _ => value)")

    def test_inverse_two_halves_of_the_state_exchanged_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION,
                               "core.core_arch.x86.sha._mm_sha256rnds2_epu32 lane.cdgh lane.abef\n",
                               "core.core_arch.x86.sha._mm_sha256rnds2_epu32 lane.abef lane.cdgh\n")

    def test_inverse_the_same_round_inputs_twice_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION, "_mm_shuffle_epi32 14#i32 round_input",
                               "_mm_shuffle_epi32 4#i32 round_input")

    def test_inverse_a_schedule_without_the_word_seven_back_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION, "_mm_add_epi32 with_sigma_zero seven_back",
                               "_mm_add_epi32 with_sigma_zero third")

    def test_inverse_a_group_of_words_too_few_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION, "SCHEDULE_EXTENSION_GROUPS : Std.Usize := 12#usize",
                               "SCHEDULE_EXTENSION_GROUPS : Std.Usize := 11#usize")

    def test_inverse_a_state_from_before_the_block_not_added_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION, "sha256_x86_lanes.add_lanes_before_block lanes2 lanes\n",
                               "ok lanes2\n")

    def test_inverse_an_odd_last_lane_forgotten_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION,
                               "let a1 ← sha256_x86_lanes.compress_loaded_blocks a\n    let lane1 :=",
                               "let a1 ← ok a\n    let lane1 :=")

    def test_inverse_an_odd_last_block_not_hashed_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Hashes", TRANSLATION, "let a4 ← sha256_x86_lanes.hash_lanes start_state a1 a3",
                               "let a4 ← ok a3")

    def test_inverse_blocks_hashed_together_told_as_one_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Engine", TRANSLATION,
                               "ok (some i, whole_work.Work.Blocks { b with outputs })",
                               "ok (some 1#usize, whole_work.Work.Blocks { b with outputs })")

    def test_inverse_a_long_message_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.EngineCounts", TRANSLATION,
                               "{ self with engine := { kind := self.engine.kind } } i\n",
                               "{ self with engine := { kind := self.engine.kind } } 0#usize\n")


@NEEDS_THE_TOOLS
class X86Avx2Tests(TestsOfEveryEngine, EngineWithMistakes):
    """Mistakes in the AVX2 instructions of x86-64, in the engine that computes whole keys with them, and in the engine on
    the SHA instructions, which is in this build too."""

    ENGINE = X86_AVX2
    INSTRUCTIONS = AVX2_INSTRUCTIONS
    LEMMAS = "Spec.Instructions.Avx2Lemmas"
    DEFINED_FOR_THE_CHECK = "Rust.Extracted.FunsExternal"
    NOT_THE_ANSWER = ("_mm256_andnot_si256", "~~~source1 &&& source2", "source1 &&& ~~~source2")

    def test_breaking_bytes_all_taken_from_the_low_half_by_pshufb_are_refused(self):
        self.assert_instruction_refused_by("Rust.Avx2Values", "byte source (16 * (position / 16) + (chooses",
                                           "byte source (0 * (position / 16) + (chooses")

    def test_breaking_the_low_quadword_taken_by_punpckhqdq_is_refused(self):
        self.assert_instruction_refused_by("Rust.Avx2Values", "| 1 => qword source2 1", "| 1 => qword source2 0")

    def test_breaking_numbers_compared_without_their_sign_by_pcmpgtd_are_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(dword source2 position).slt", "(dword source2 position).ult")

    def test_breaking_zeros_brought_in_by_psrad_are_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(dword source position).sshiftRight bounded",
                                           "dword source position >>> bounded")

    def test_breaking_the_other_source_inverted_by_pandn_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "~~~source1 &&& source2", "source1 &&& ~~~source2")

    def test_breaking_the_other_sigma_in_sha256msg1_of_the_engine_under_is_refused(self):
        self.assert_instruction_refused_by("Spec.Instructions.X86Lemmas", "(w0 + smallSigma0 w1)",
                                           "(w0 + smallSigma1 w1)", INSTRUCTIONS)

    def test_inverse_a_state_not_added_by_the_engine_under_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.X86Lanes", TRANSLATION, "sha256_x86_lanes.add_lanes_before_block lanes2 lanes\n",
                               "ok lanes2\n")

    def test_inverse_a_rotation_by_one_bit_more_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Vectors", TRANSLATION, "avx2_vectors.rotated 6#i32 26#i32",
                               "avx2_vectors.rotated 7#i32 25#i32")

    def test_inverse_two_variables_of_the_state_exchanged_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Rounds", TRANSLATION, "[ mi6, a1, b, c, mi7, e, f, g ]",
                               "[ mi7, a1, b, c, mi6, e, f, g ]")

    def test_inverse_a_word_ten_places_further_in_the_schedule_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Rounds", TRANSLATION,
                               "let mi3 ← avx2_vectors.sum mi mi2\n    let i3 ← 0#usize + 9#usize",
                               "let mi3 ← avx2_vectors.sum mi mi2\n    let i3 ← 0#usize + 10#usize")

    def test_inverse_two_values_loaded_in_the_place_of_each_other_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Values", TRANSLATION, "first, second, third, fourth, fifth",
                               "second, first, third, fourth, fifth")

    def test_inverse_one_byte_out_of_order_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Values", TRANSLATION, "_mm256_set_epi64x 868365760874482187#i64",
                               "_mm256_set_epi64x 868365760874482186#i64")

    def test_inverse_a_value_that_begins_in_the_wrong_word_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Tails", TRANSLATION, "avx2_vectors.straddling before1 mi1",
                               "avx2_vectors.straddling mi1 before1")

    def test_inverse_a_length_that_counts_addresses_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Tails", TRANSLATION, "let i1 ← value_count * params.HASH_SIZE_BYTES",
                               "let i1 ← value_count * params.ADDRESS_SIZE_BYTES")

    def test_inverse_two_words_of_the_schedule_exchanged_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Tails", TRANSLATION, "avx2_hashes.next_word part_of_17 mi35 mi36",
                               "avx2_hashes.next_word part_of_17 mi36 mi35")

    def test_inverse_a_place_of_the_last_group_read_twice_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Blocks", TRANSLATION,
                               "let i12 ← lift (core.cmp.impls.OrdUsize.min i11 last)",
                               "let i12 ← lift (core.cmp.impls.OrdUsize.min i9 last)")

    def test_inverse_eight_hashes_written_in_one_place_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Blocks", TRANSLATION, "let i ← first + lane", "let i ← first + 0#usize")

    def test_inverse_a_chain_that_goes_on_after_its_end_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Walk", TRANSLATION, "avx2_vectors.selected still_walks hashed values",
                               "avx2_vectors.selected still_walks values hashed")

    def test_inverse_a_step_without_its_own_address_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Walk", TRANSLATION, "ok (cont (values1, index_words1, step1))",
                               "ok (cont (values1, index_words, step1))")

    def test_inverse_the_number_of_a_chain_in_another_word_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Heads", TRANSLATION, "let i1 ← avx2_hashes.HEAD_WORDS - 1#usize",
                               "let i1 ← avx2_hashes.HEAD_WORDS - 2#usize")

    def test_inverse_the_chains_without_a_step_forgotten_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Order", TRANSLATION, "if more_steps > 0#u8", "if more_steps > 1#u8")

    def test_inverse_ends_written_by_lane_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Lists", TRANSLATION, "let s ← Slice.update values i a\n",
                               "let s ← Slice.update values lane a\n")

    def test_inverse_a_first_block_not_counted_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Alone", TRANSLATION,
                               "let stream ← sha256_stream.Sha256Stream.resume start_state i\n",
                               "let stream ← sha256_stream.Sha256Stream.resume start_state 0#u64\n")

    def test_inverse_a_key_hashed_under_the_address_of_its_chains_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Keys", TRANSLATION, "compress_values_alone start_state self.public_key s",
                               "compress_values_alone start_state self.chains s")

    def test_inverse_a_key_believed_when_nothing_was_done_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Keys", TRANSLATION, "let o ← core.bool.Bool.then_some b output1",
                               "let o ← core.bool.Bool.then_some (!b) output1")

    def test_inverse_two_children_exchanged_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.Avx2Fors", TRANSLATION, "(Array.make 2#usize [ lefts, rights ])",
                               "(Array.make 2#usize [ rights, lefts ])")

    def test_inverse_a_node_under_the_address_of_the_level_below_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Avx2Fors", TRANSLATION,
                               "avx2_tweakable.group_of_nodes start address height1 indexes1",
                               "avx2_tweakable.group_of_nodes start address height indexes1")

    def test_inverse_a_lone_block_told_as_two_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.Engine", TRANSLATION, "ok (1#usize, { self with outputs := s })",
                               "ok (2#usize, { self with outputs := s })")

    def test_inverse_a_whole_work_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.EngineCounts", TRANSLATION,
                               "{ self with engine := { kind := self.engine.kind } } compressions\n",
                               "{ self with engine := { kind := self.engine.kind } } 0#usize\n")

    def test_inverse_the_address_of_a_key_in_the_place_of_its_chains_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.EngineKeys", TRANSLATION, "let a1 ← address.Address.wots_c_public_key leaf\n",
                               "let a1 ← address.Address.wots_c_grind leaf\n")


@NEEDS_THE_TOOLS
class ArmSha2Tests(TestsOfEveryEngine, EngineWithMistakes):
    """Mistakes in the SHA-2 instructions of 64-bit Arm, and in the engine that computes whole keys with them."""

    ENGINE = ARM_SHA2
    INSTRUCTIONS = "ShrincsProofs/Spec/Instructions/Arm.lean"
    LEMMAS = "Spec.Instructions.ArmLemmas"
    DEFINED_FOR_THE_CHECK = "Rust.Extracted.FunsExternal"
    NOT_THE_ANSWER = ("vsha256su0q_u32", "(elt >>> 3)) + word destination e", "(elt >>> 3))")

    def test_breaking_a_choice_taken_the_other_way_round_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "((y ^^^ z) &&& x) ^^^ z", "((y ^^^ z) &&& x) ^^^ y")

    def test_breaking_a_majority_that_is_an_or_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(x &&& y) ||| ((x ||| y) &&& z)", "(x &&& y) ||| (x ||| y)")

    def test_breaking_a_rotation_by_one_bit_less_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "x.rotateRight 25", "x.rotateRight 24")

    def test_breaking_the_other_half_given_by_sha256h2_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(sha256hash n destination m).y", "(sha256hash n destination m).x")

    def test_breaking_a_word_not_added_by_sha256su0_is_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "(elt >>> 3)) + word destination e", "(elt >>> 3))")

    def test_breaking_older_words_in_sha256su1_are_refused(self):
        self.assert_instruction_refused_by(self.LEMMAS, "next result1 3 ++ next result0 2",
                                           "next (word m 3) 3 ++ next (word m 2) 2")

    def test_breaking_a_half_put_in_the_lower_place_is_refused(self):
        self.assert_instruction_refused_by("Rust.ArmLanes", "(low high : HalfRegister) : Register := high ++ low",
                                           "(low high : HalfRegister) : Register := low ++ high")

    def test_inverse_a_state_stored_with_two_words_exchanged_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmLanes", TRANSLATION,
                               "word_a, word_b, word_c, word_d, word_e, word_f, word_g, word_h\n      ])",
                               "word_b, word_a, word_c, word_d, word_e, word_f, word_g, word_h\n      ])")

    def test_inverse_a_group_of_words_too_few_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmLanes", TRANSLATION,
                               "sha256_arm_lanes.SCHEDULE_EXTENSION_GROUPS : Std.Usize := 12#usize",
                               "sha256_arm_lanes.SCHEDULE_EXTENSION_GROUPS : Std.Usize := 11#usize")

    def test_inverse_chains_that_stop_one_step_early_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.ArmKeys", TRANSLATION, "arm_tweakable.LAST_INDEX i)", "14#u8 i)")

    def test_inverse_a_key_hashed_under_the_address_of_its_chains_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmKeys", TRANSLATION, "(Array.make 1#usize [ self.public_key ])\n",
                               "(Array.make 1#usize [ self.chains ])\n")

    def test_inverse_a_climb_under_the_address_of_the_level_below_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmClimb", TRANSLATION, "arm_tweakable.end_of_ancestor height1 i\n",
                               "arm_tweakable.end_of_ancestor height i\n")

    def test_inverse_a_tree_that_climbs_on_its_neighbour_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmFors", TRANSLATION, "arm_tweakable.Trees.children self uxt5 second height",
                               "arm_tweakable.Trees.children self uxt5 first height")

    def test_inverse_a_whole_work_left_out_of_the_count_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.EngineCounts", TRANSLATION,
                               "{ self with engine := { kind := self.engine.kind } } compressions\n",
                               "{ self with engine := { kind := self.engine.kind } } 0#usize\n")

    def test_inverse_the_addresses_of_a_key_in_the_other_order_in_the_rust_break_its_proof(self):
        self.assert_refused_by("Rust.EngineKeys", TRANSLATION, "let a1 ← address.Address.wots_c_public_key leaf\n",
                               "let a1 ← address.Address.wots_c_grind leaf\n")

    def test_inverse_a_climb_told_done_by_an_engine_that_did_nothing_in_the_rust_breaks_its_proof(self):
        self.assert_refused_by("Rust.ArmWhole", TRANSLATION, "let o ← core.bool.Bool.then_some b node\n",
                               "let o ← core.bool.Bool.then_some (!b) node\n")



if __name__ == "__main__":
    unittest.main()
