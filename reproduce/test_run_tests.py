# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of run_tests.py: python3 -B -m unittest discover -s reproduce

The name of a test starts with what it proves: passing, breaking, neutral, inverse, derived.
"""

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import time
import unittest
import unittest.mock

import run_tests

GIGABYTE = 1024**3
# Two tests that meet: each waits for the file that the other writes.
MEETING_TESTS = """import pathlib, time, unittest
class MeetingWithRocqTests(unittest.TestCase):
    def meet(self, mine, other):
        pathlib.Path(mine).touch()
        limit = time.monotonic() + 20
        while not pathlib.Path(other).exists():
            self.assertLess(time.monotonic(), limit, "it ran alone")
            time.sleep(0.01)
    def test_passing_first(self):
        self.meet("first", "second")
    def test_passing_second(self):
        self.meet("second", "first")
"""


def time_out_once_there_is(file):
    """A program whose limit of time is reached as soon as the file is written, however slow the machine."""
    class Program(subprocess.Popen):
        def communicate(self, input=None, timeout=None):
            if timeout is None:
                return super().communicate(input)
            while not (file.exists() and file.read_text(encoding="utf-8")):
                time.sleep(0.01)
            raise subprocess.TimeoutExpired(self.args, timeout)
    return Program


def is_soon_gone(process_id):
    """The system takes a moment to remove a program that was killed."""
    for _ in range(1000):
        try:
            os.kill(process_id, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.01)
    return False


class RunTestsTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = pathlib.Path(folder.name)

    def write(self, class_name, *bodies):
        """A file of tests, each with a name and what it does."""
        lines = ["import unittest", f"class {class_name}(unittest.TestCase):"]
        lines += [f"    def {name}(self):\n        {body}" for name, body in bodies]
        (self.folder / "test_written.py").write_text("\n".join(lines) + "\n", encoding="utf-8")

    def run_all(self, word="WithRocq"):
        """In a process of its own, since Python keeps the files of tests that it has read."""
        code = (f"import pathlib, sys; sys.path.insert(0, {str(pathlib.Path(run_tests.__file__).parent)!r}); "
                f"import run_tests; sys.exit(run_tests.run_all(pathlib.Path({str(self.folder)!r}), {word!r}))")
        process = subprocess.run([sys.executable, "-B", "-c", code], capture_output=True, text=True, check=False)
        return process.returncode, process.stdout

    def limits(self, processors, memory):
        (self.folder / "cpu.max").write_text(processors, encoding="utf-8")
        (self.folder / "memory.max").write_text(memory, encoding="utf-8")
        return unittest.mock.patch.object(run_tests, "CONTAINER_LIMITS", self.folder)

    def test_passing_two_tests_run_at_the_same_time(self):
        (self.folder / "test_meeting.py").write_text(MEETING_TESTS, encoding="utf-8")
        with unittest.mock.patch.object(run_tests, "tests_at_once", return_value=2), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            status = run_tests.run_all(self.folder, "WithRocq")
        self.assertEqual(status, 0, printed.getvalue())
        self.assertEqual(printed.getvalue().count(" ... ok\n"), 2)

    def test_breaking_a_test_that_fails_is_named_with_what_it_printed(self):
        self.write("WrittenWithRocqTests", ("test_passing_one", "self.assertEqual(1, 1)"),
                   ("test_passing_two", "self.fail('the reason')"))
        status, printed = self.run_all()
        self.assertEqual(status, 1)
        self.assertIn("test_passing_two ... FAILED", printed)
        self.assertIn("the reason", printed)
        self.assertIn("test_passing_one ... ok", printed)

    def test_breaking_a_skipped_test_is_a_failure(self):
        self.write("WrittenWithRocqTests", ("test_passing_one", "self.skipTest('no prover')"))
        status, printed = self.run_all()
        self.assertEqual((status, " ... ok" in printed), (1, False))

    def test_breaking_a_test_that_never_ends_fails_and_takes_its_programs_with_it(self):
        started = self.folder / "started"
        self.write("EndlessWithRocqTests", ("test_passing_one", "import subprocess, sys; program = subprocess.Popen(["
                                            "sys.executable, '-c', 'import time; time.sleep(60)']); "
                                            f"open({str(started)!r}, 'w').write(str(program.pid)); program.wait()"))
        with unittest.mock.patch("subprocess.Popen", time_out_once_there_is(started)):
            has_passed, seconds, output = run_tests.run(self.folder, "test_written.EndlessWithRocqTests")
        self.assertEqual((has_passed, seconds < 60), (False, True))
        self.assertIn(f"still running after {run_tests.TIME_LIMIT_OF_A_TEST_SECONDS} seconds", output)
        self.assertTrue(is_soon_gone(int(started.read_text(encoding="utf-8"))))

    def test_breaking_a_word_that_no_class_has_is_refused(self):
        self.write("WrittenWithRocqTests", ("test_passing_one", "pass"))
        self.assertEqual(self.run_all("WithLean"), (1, ""))

    def test_neutral_the_name_of_a_test_does_not_choose_it(self):
        self.write("WrittenTests", ("test_passing_WithRocq", "pass"))
        self.assertEqual(self.run_all()[0], 1)

    def test_inverse_a_machine_with_little_memory_runs_one_test_at_a_time(self):
        one_test = run_tests.MEMORY_OF_A_TEST_BYTES
        machine = {"SC_PAGE_SIZE": 1, "SC_PHYS_PAGES": 16 * one_test}
        for processors, memory, expected in (("400000 100000", 5 * one_test, 4), ("400000 100000", 2 * one_test, 2),
                                             ("400000 100000", 2 * one_test - 1, 1), ("100000 100000", 5 * one_test, 1),
                                             ("50000 100000", GIGABYTE, 1)):
            with self.limits(processors, str(memory)), unittest.mock.patch("os.sysconf", side_effect=machine.get):
                self.assertEqual(run_tests.tests_at_once(), expected, (processors, memory))

    def test_derived_a_test_is_given_the_memory_that_the_pages_ask_for(self):
        asked = f"{run_tests.MEMORY_OF_A_TEST_BYTES // GIGABYTE} GB of memory"
        for name in ("README.md", "reproduce.sh"):
            page = pathlib.Path(run_tests.__file__).parent.parent / name
            self.assertIn(asked, page.read_text(encoding="utf-8"), name)

    def test_derived_the_copy_without_a_change_starts_first(self):
        self.write("OrderWithRocqTests", ("test_inverse_a_mistake", "pass"), ("test_neutral_the_copy", "pass"))
        names = [line.split()[2].split(".")[-1] for line in self.run_all()[1].splitlines() if " ... " in line]
        self.assertEqual(sorted(names), ["test_inverse_a_mistake", "test_neutral_the_copy"])
        chosen = run_tests.chosen_tests(self.folder, "WithRocq")
        self.assertTrue(chosen[0].endswith("test_neutral_the_copy"), chosen)


if __name__ == "__main__":
    unittest.main()
