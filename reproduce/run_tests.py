# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Runs the tests whose class has this word in its name, several at once, and prints a line for each.

    python3 reproduce/run_tests.py WithRocq

Each of these tests works in a copy of its own, most of them to compile the proofs again after a mistake: one after
the other, they take hours. The status is 0 when all of them passed. A test that is skipped here is a failure: the ones
that are asked for are meant to run.
"""

import argparse
import concurrent.futures
import os
import pathlib
import signal
import subprocess
import sys
import time
import unittest

TESTS = pathlib.Path(__file__).resolve().parent.parent / "tests"
# What a test may take: one of them compiles every proof, and Rocq holds up to 9 GB for the last one. With less, the
# system stops it.
MEMORY_OF_A_TEST_BYTES = 10 * 1024**3
# The longest test compiles every proof, in less than an hour on one processor.
TIME_LIMIT_OF_A_TEST_SECONDS = 4 * 60 * 60
# Where Linux writes the limits of a container.
CONTAINER_LIMITS = pathlib.Path("/sys/fs/cgroup")
NO_LIMIT = "max"


def limit_of_container(name):
    """The words of a file of limits, or none: outside a container, or when it sets no limit."""
    file = CONTAINER_LIMITS / name
    words = file.read_text(encoding="utf-8").split() if file.exists() else []
    return [] if words[:1] == [NO_LIMIT] else words


def available_processors():
    quota_and_period = limit_of_container("cpu.max")
    if not quota_and_period:
        return os.cpu_count() or 1
    quota, period = map(int, quota_and_period)
    return max(1, quota // period)


def available_memory_bytes():
    limit = limit_of_container("memory.max")
    of_the_machine = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    return min(int(limit[0]), of_the_machine) if limit else of_the_machine


def tests_at_once():
    return max(1, min(available_processors(), available_memory_bytes() // MEMORY_OF_A_TEST_BYTES))


def tests_in(suite):
    """The names of the tests of a suite, which holds suites and tests."""
    for part in suite:
        if isinstance(part, unittest.TestSuite):
            yield from tests_in(part)
        else:
            yield part.id()


def chosen_tests(folder, word):
    """The tests to run. Those that change nothing compile every proof: the longest, they start first."""
    names = [name for name in tests_in(unittest.TestLoader().discover(str(folder))) if word in name.split(".")[-2]]
    return sorted(names, key=lambda name: ("test_neutral_" not in name, name))


def run(folder, name):
    """Whether the test ran and passed, how long it took, and what it printed."""
    start = time.monotonic()
    process = subprocess.Popen([sys.executable, "-m", "unittest", name], cwd=folder, stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        output, _ = process.communicate(timeout=TIME_LIMIT_OF_A_TEST_SECONDS)
    except subprocess.TimeoutExpired:
        # With its group: a prover that the test started would go on without it.
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        output += f"still running after {TIME_LIMIT_OF_A_TEST_SECONDS} seconds\n"
    has_passed = process.returncode == 0 and "skipped=" not in output
    return has_passed, time.monotonic() - start, output


def run_all(folder, word):
    names = chosen_tests(folder, word)
    if not names:
        print(f"No test has {word} in the name of its class.", file=sys.stderr)
        return 1
    failed_count = 0
    with concurrent.futures.ThreadPoolExecutor(tests_at_once()) as executor:
        started = {executor.submit(run, folder, name): name for name in names}
        for finished in concurrent.futures.as_completed(started):
            has_passed, seconds, output = finished.result()
            print(f"{seconds:.0f} s {started[finished]} ... {'ok' if has_passed else 'FAILED'}", flush=True)
            if not has_passed:
                failed_count += 1
                print(output, flush=True)
    print(f"{len(names)} tests, {failed_count} failed")
    return 1 if failed_count else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("word")
    sys.exit(run_all(TESTS, parser.parse_args().word))
