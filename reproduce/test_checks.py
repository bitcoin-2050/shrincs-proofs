# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of what checks.py chooses to run: python3 -B -m unittest discover -s reproduce

The name of a test starts with what it proves: passing, breaking, neutral, inverse, derived.
"""

import os
import pathlib
import re
import subprocess
import types
import unittest

import checks

LIBRARY = pathlib.Path("/library")
SKIPPED_TEST = re.compile(r"^(test_\w+) \((\S+)\)(?:\n.*)? \.\.\. skipped", re.MULTILINE)


def arguments_of(chosen_checks):
    """What each check runs, in words."""
    return {check.title: [" ".join(map(str, command.arguments)) for command in check.commands]
            for check in chosen_checks}


def chosen_checks():
    """The checks of both images, those of the engines included."""
    options = types.SimpleNamespace(work=pathlib.Path("/work"), aeneas=pathlib.Path("/aeneas"))
    crate = pathlib.Path("/crate")
    of_the_engines = [check for engine in checks.ENGINES
                      for check in checks.engine_checks(options, engine, crate, LIBRARY)]
    return [*checks.rust_checks(options, crate, LIBRARY), *of_the_engines, *checks.c_checks(options, LIBRARY)]


class ChosenTestsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        """The tests that are skipped when the library is not given, with their classes."""
        command = checks.tests()
        run = subprocess.run(command.arguments, cwd=command.folder, capture_output=True, text=True, check=True)
        cls.skipped_tests = SKIPPED_TEST.findall(run.stderr)
        cls.output = run.stderr

    def test_passing_each_test_that_is_skipped_without_the_library_is_run_by_one_check(self):
        self.assertNotEqual(self.skipped_tests, [])
        words = " ".join(sum(arguments_of(chosen_checks()).values(), []))
        choices = re.findall(r"(?: -k|run_tests\.py) (\S+)", words)
        for name, place in self.skipped_tests:
            self.assertEqual(sum(choice in place for choice in choices), 1, f"{place}: {name}")

    def test_breaking_a_skipped_test_is_not_counted(self):
        counted = re.findall(checks.PASSED_TESTS, self.output, re.MULTILINE)
        tests_ran = int(re.search(r"^Ran (\d+) tests in ", self.output, re.MULTILINE)[1])
        self.assertEqual(len(counted), tests_ran - len(self.skipped_tests))

    def test_neutral_the_short_run_calls_no_prover_for_a_test(self):
        for check in chosen_checks():
            if check.is_quick:
                words = " ".join(sum(arguments_of([check]).values(), []))
                self.assertNotIn(checks.WITH_LEAN, words, check.title)
                self.assertNotIn(checks.WITH_ROCQ, words, check.title)

    def test_inverse_a_prover_is_called_only_when_the_library_is_given(self):
        for check in chosen_checks():
            for command in check.commands:
                needs_the_library = "-k" in command.arguments or "reproduce/run_tests.py" in command.arguments
                self.assertEqual(checks.LIBRARY_VARIABLE in command.environment, needs_the_library, check.title)

    def test_derived_only_the_series_whose_tests_have_a_limit_goes_without_one(self):
        without_limit = [command.arguments for check in chosen_checks() for command in check.commands
                         if command.limits_itself]
        self.assertEqual([arguments[2] for arguments in without_limit], ["reproduce/run_tests.py"])

    def test_derived_each_image_runs_the_tests_of_its_prover_alone(self):
        options = types.SimpleNamespace(work=pathlib.Path("/work"), aeneas=pathlib.Path("/aeneas"))
        of_the_rust = str(arguments_of(checks.rust_checks(options, pathlib.Path("/crate"), LIBRARY)))
        of_the_c = str(arguments_of(checks.c_checks(options, LIBRARY)))
        self.assertEqual([checks.WITH_LEAN in of_the_rust, checks.WITH_ROCQ in of_the_rust], [True, False])
        self.assertEqual([checks.WITH_LEAN in of_the_c, checks.WITH_ROCQ in of_the_c], [False, True])


class EngineChecksTests(unittest.TestCase):
    """The proofs of an engine on the instructions of a processor are checked when they are asked for."""

    OPTIONS = types.SimpleNamespace(work=pathlib.Path("/work"), aeneas=pathlib.Path("/aeneas"))
    CRATE = pathlib.Path("/crate")

    def asked_by_reproduce(self, *arguments):
        """What the command answers before it starts anything, with this folder in the place of the code."""
        environment = {**os.environ, "CRATE": str(checks.PROOFS), "LIBRARY": str(checks.PROOFS)}
        return subprocess.run(("sh", checks.PROOFS / "reproduce.sh", *arguments), env=environment, capture_output=True,
                              text=True, check=False)

    def test_passing_each_engine_is_replayed_then_its_mistakes_are_tried(self):
        for engine, tests_name in checks.ENGINES.items():
            replay, mistakes = checks.engine_checks(self.OPTIONS, engine, self.CRATE, LIBRARY)
            self.assertIn(f"--engine {engine}", arguments_of([replay])[replay.title][0])
            self.assertIn(f"-k {tests_name}", arguments_of([mistakes])[mistakes.title][0])
            self.assertEqual([replay.is_quick, mistakes.is_quick], [True, False])

    def test_breaking_an_engine_asked_without_the_rust_alone_is_refused_at_once(self):
        for arguments in (("--engine", "x86-sha-ni"), ("c", "--engine", "x86-sha-ni"), ("--quick", "--engine=x86-sha-ni")):
            answer = self.asked_by_reproduce(*arguments)
            self.assertEqual(answer.returncode, 2, answer.stderr)
            self.assertRegex(answer.stderr, "^--engine is about the Rust: ")

    def test_neutral_without_the_option_nothing_speaks_of_an_engine(self):
        for check in (*checks.rust_checks(self.OPTIONS, self.CRATE, LIBRARY), *checks.c_checks(self.OPTIONS, LIBRARY)):
            words = " ".join(arguments_of([check])[check.title])
            self.assertNotIn("--engine", words)
            for tests_name in checks.ENGINES.values():
                self.assertNotIn(f"-k {tests_name}", words)

    def test_inverse_the_count_of_the_default_build_and_that_of_an_engine_are_both_read(self):
        for printed in ("Rust: 54 theorems", "Rust with x86-sha-ni: 3 theorems"):
            self.assertRegex(printed, checks.RUST_THEOREMS)

    def test_derived_the_engines_offered_are_those_whose_proofs_are_here(self):
        folders = sorted(folder.name for folder in (checks.PROOFS / "engines").iterdir() if folder.is_dir())
        self.assertEqual(sorted(checks.ENGINES), folders)


if __name__ == "__main__":
    unittest.main()
