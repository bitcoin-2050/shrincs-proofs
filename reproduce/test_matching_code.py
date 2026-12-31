# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of matching_code.py, on small repositories made for them."""

import hashlib
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

import matching_code

READ_BY_THE_PROOFS = "src/hash.rs"
NOT_READ = "src/sign.rs"


class MatchingCode(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = pathlib.Path(folder.name)
        self.code = self.folder / "code"
        (self.code / "src").mkdir(parents=True)
        self.git("init", "--quiet")

    def git(self, *arguments):
        author = ("-c", "user.name=test", "-c", "user.email=test@example.org")
        run = subprocess.run(("git", "-C", str(self.code), *author, *arguments), capture_output=True, check=True)
        return run.stdout.decode().strip()

    def commit(self, **contents):
        """Writes the files `hash` and `sign`, and returns the commit that holds them."""
        for name, content in contents.items():
            (self.code / "src" / f"{name}.rs").write_text(content, encoding="utf-8")
        self.git("add", "--all")
        self.git("commit", "--quiet", "--message", "a change")
        return self.git("rev-parse", "HEAD")

    def digests_of(self, content):
        digests_file = self.folder / "digests.sha256"
        digest = hashlib.sha256(content.encode()).hexdigest()
        digests_file.write_text(f"{digest}  {READ_BY_THE_PROOFS}\n", encoding="utf-8")
        return digests_file

    def find(self, content, history=None):
        return matching_code.check_out_matching_code(history or self.code, self.digests_of(content),
                                                     self.folder / "found")

    def test_passing_the_last_commit_is_taken_when_its_files_match(self):
        self.commit(hash="one", sign="a")
        last = self.commit(hash="two")
        self.assertEqual(self.find("two"), last)
        self.assertEqual((self.folder / "found" / READ_BY_THE_PROOFS).read_text(encoding="utf-8"), "two")

    def test_passing_an_older_commit_is_taken_when_the_code_went_on(self):
        proved = self.commit(hash="one", sign="a")
        self.commit(hash="two")
        self.assertEqual(self.find("one"), proved)
        self.assertEqual((self.folder / "found" / READ_BY_THE_PROOFS).read_text(encoding="utf-8"), "one")

    def test_breaking_code_without_the_files_of_the_proofs_is_refused(self):
        self.commit(hash="one", sign="a")
        with self.assertRaisesRegex(matching_code.NoMatchingCode, "no commit has the files"):
            self.find("three")

    def test_breaking_code_where_the_file_does_not_exist_is_refused(self):
        self.commit(sign="a")
        with self.assertRaisesRegex(matching_code.NoMatchingCode, "no commit has the files"):
            self.find("one")

    def test_neutral_a_change_to_a_file_the_proofs_do_not_read_is_kept(self):
        self.commit(hash="one", sign="a")
        last = self.commit(sign="b")
        self.assertEqual(self.find("one"), last)
        self.assertEqual((self.folder / "found" / NOT_READ).read_text(encoding="utf-8"), "b")

    def test_inverse_a_bundle_gives_what_the_repository_gives(self):
        proved = self.commit(hash="one", sign="a")
        self.commit(hash="two")
        bundle = self.folder / "code.bundle"
        self.git("bundle", "create", "--quiet", str(bundle), "HEAD")
        self.assertEqual(self.find("one", bundle), proved)

    def test_derived_git_gives_no_advice_to_whoever_replays_the_proofs(self):
        self.commit(hash="one", sign="a")
        bundle = self.folder / "code.bundle"
        self.git("bundle", "create", "--quiet", str(bundle), "HEAD")
        check_out = "import sys, matching_code; matching_code.check_out_matching_code(*sys.argv[1:])"
        # As in the image: Git has no settings of its own there.
        no_settings = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        run = subprocess.run((sys.executable, "-c", check_out, bundle, self.digests_of("one"), self.folder / "found"),
                             cwd=pathlib.Path(__file__).parent, env=no_settings, capture_output=True, text=True,
                             check=True)
        self.assertEqual(run.stdout + run.stderr, "")

    def test_derived_the_repository_of_the_code_is_left_as_it_is(self):
        self.commit(hash="one", sign="a")
        last = self.commit(hash="two")
        self.find("one")
        self.assertEqual(self.git("rev-parse", "HEAD"), last)
        self.assertEqual(self.git("status", "--porcelain"), "")


if __name__ == "__main__":
    unittest.main()
