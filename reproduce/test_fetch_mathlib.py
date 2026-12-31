# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of fetch_mathlib.sh, with a program that notes what `lake` is asked.

    python3 -B -m unittest discover -s reproduce

The name of a test starts with what it proves: passing, breaking, neutral, inverse, derived.
"""

import os
import pathlib
import subprocess
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().parent / "fetch_mathlib.sh"
RING, POINT = "Mathlib.Tactic.Ring", "Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point"
# It writes each call on a line, and refuses the one whose first word is in REFUSED.
FAKE_LAKE = """#!/bin/sh
echo "$*" >> "$CALLS"
[ "$1" != "${REFUSED:-}" ]
"""


class FetchMathlibTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = pathlib.Path(folder.name)
        self.calls = self.folder / "calls.txt"
        (self.folder / "bin").mkdir()
        lake = self.folder / "bin/lake"
        lake.write_text(FAKE_LAKE, encoding="utf-8")
        lake.chmod(0o755)

    def write(self, name, *lines):
        path = self.folder / "proofs" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    def fetch(self, refused=""):
        """The status of the script, and what it asked `lake`."""
        environment = {**os.environ, "PATH": f"{self.folder / 'bin'}:{os.environ['PATH']}", "CALLS": str(self.calls),
                       "REFUSED": refused, "TMPDIR": str(self.folder)}
        run = subprocess.run(["sh", str(SCRIPT), "."], cwd=self.folder / "proofs", env=environment, check=False)
        return run.returncode, self.calls.read_text(encoding="utf-8").splitlines()

    def test_passing_the_parts_that_the_proofs_import_are_downloaded(self):
        self.write("Field.lean", f"import {RING}")
        self.write("Curve.lean", f"public import {POINT}")
        status, calls = self.fetch()
        self.assertEqual((status, calls[0]), (0, f"exe cache get {POINT} {RING}"))

    def test_breaking_a_part_still_to_compile_stops_the_image(self):
        self.write("Field.lean", f"import {RING}")
        status, calls = self.fetch(refused="build")
        self.assertNotEqual(status, 0)
        self.assertEqual(calls[-1], f"build --no-build {RING}")

    def test_neutral_the_packages_and_the_other_imports_ask_for_nothing(self):
        self.write("Field.lean", f"import {RING}", "import Aeneas", f"-- import {POINT}")
        self.write(".lake/packages/mathlib/Curve.lean", f"import {POINT}")
        self.assertEqual(self.fetch()[1][0], f"exe cache get {RING}")

    def test_inverse_what_is_downloaded_is_what_is_checked(self):
        self.write("Curve.lean", f"import {POINT}", f"import {RING}")
        downloaded, checked = self.fetch()[1]
        self.assertEqual(downloaded.removeprefix("exe cache get "), checked.removeprefix("build --no-build "))

    def test_derived_each_part_is_asked_for_once_and_nothing_is_left_behind(self):
        self.write("Field.lean", f"import {RING}")
        self.write("Scalar.lean", f"public import {RING}")
        self.assertEqual(self.fetch()[1][0], f"exe cache get {RING}")
        self.assertEqual(sorted(path.name for path in self.folder.iterdir()), ["bin", "calls.txt", "proofs"])


if __name__ == "__main__":
    unittest.main()
