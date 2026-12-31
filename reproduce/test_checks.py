# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of what checks.py chooses to run: python3 -B -m unittest discover -s reproduce

The name of a test starts with what it proves: passing, breaking, neutral, inverse, derived.
"""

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
    """The checks of both images."""
    options = types.SimpleNamespace(work=pathlib.Path("/work"), aeneas=pathlib.Path("/aeneas"))
    return [*checks.rust_checks(options, pathlib.Path("/crate"), LIBRARY), *checks.c_checks(options, LIBRARY)]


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


if __name__ == "__main__":
    unittest.main()
