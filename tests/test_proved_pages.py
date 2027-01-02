# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Tests of the pages of proved/, of the README, and of tools/proved_pages.py, which checks them.

They read text only, and need neither Lean nor Rocq:

    python3 -m unittest discover tests -p test_proved_pages.py
"""

import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

PROOFS_FOLDER = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROOFS_FOLDER / "tools"))

import check_proofs  # noqa: E402  (the folder is added to the path just above)
import proved_pages  # noqa: E402

# The folders of the proofs that are written by hand, and the one that Aeneas writes, which the README does not count.
WRITTEN_FOLDERS = ("ShrincsProofs", "engines", "c/proofs", "c/import", "c/vectors", "tests/vectors")
TRANSLATION_FOLDER = "ShrincsProofs/Rust/Extracted"
# The README gives the count of lines rounded down to this.
ROUNDED_LINES = 100
# Whoever looks here for the proofs of the other signature finds the way.
OTHER_PROOFS = "https://github.com/bitcoin-2050/p521-schnorr-proofs"
# A theorem that the tests move, take away or list twice: its page, its name there, its file and its function.
MOVED_PAGE = "1-sha256.md"
MOVED_THEOREM = "compress_block_spec"
MOVED_FILE = "ShrincsProofs/Rust/Sha256.lean"
MOVED_FUNCTION = "sha256_portable::compress_block"

PAGES_WITH_LINKS = ("README.md", "ASSUMPTIONS.md", "CONTRIBUTING.md", "reproduce/README.md")
# What Lean and Rocq take in place of a proof.
MISSING_PROOF = re.compile(r"\b(?:sorry|Admitted)\b")
LINK = re.compile(r"\[([^\]]+)\]\(([^)\s]+)\)")
CODE_BLOCK = re.compile(r"^```.*?^```$", re.MULTILINE | re.DOTALL)


def anchors_of(page):
    """The anchors that GitHub gives to the titles of a page."""
    titles = re.findall(r"^#+ (.+)$", CODE_BLOCK.sub("", page.read_text()), re.MULTILINE)
    return {re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-") for title in titles}


class CheckedPagesTests(unittest.TestCase):
    """A copy of the pages and of the proofs, to change them."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve() / "proofs"
        not_copied = shutil.ignore_patterns(".git", ".lake", "_build", "generated-clightgen", "reproduce-results")
        shutil.copytree(PROOFS_FOLDER, self.folder, ignore=not_copied)
        self.page = self.folder / "proved" / MOVED_PAGE
        self.entry = next(link[0] for link in proved_pages.LISTED_THEOREM.finditer(self.page.read_text())
                          if link["name"] == MOVED_THEOREM)

    def change(self, file, old_text, new_text):
        text = file.read_text()
        self.assertEqual(text.count(old_text), 1, old_text)
        file.write_text(text.replace(old_text, new_text))

    def assert_refused(self, reason):
        with self.assertRaisesRegex(proved_pages.PageError, reason):
            proved_pages.check_pages(self.folder)

    def test_passing_the_pages_as_they_are_are_accepted(self):
        proved_pages.check_pages(self.folder)

    def test_breaking_a_theorem_on_no_page_is_refused_by_name(self):
        self.change(self.page, self.entry, "")
        self.assert_refused(rf"\.{MOVED_THEOREM}, about {MOVED_FUNCTION}, is listed 0 times .* and 1 times")

    def test_breaking_a_theorem_listed_twice_is_refused_by_name(self):
        last_page = proved_pages.pages_in_order(self.folder)[-1]
        last_page.write_text(f"{last_page.read_text()}\n{self.entry}\n")
        self.assert_refused(rf"\.{MOVED_THEOREM}, about {MOVED_FUNCTION}, is listed 2 times .* and 1 times")

    def test_breaking_a_theorem_beside_another_function_is_refused(self):
        self.change(self.page, self.entry, self.entry.replace(f"`{MOVED_FUNCTION}`", "`another_function`"))
        self.assert_refused("is listed [01] times .* and [01] times in theorems.json")

    def test_breaking_a_link_to_another_line_is_refused_with_the_right_line(self):
        line = int(self.entry.rpartition("#L")[2].rstrip(")"))
        self.change(self.page, self.entry, self.entry.replace(f"#L{line})", f"#L{line + 1})"))
        self.assert_refused(f"^{MOVED_PAGE}: {MOVED_THEOREM} is stated on line {line} of {MOVED_FILE}, "
                            f"and the link leads to line {line + 1}$")

    def test_breaking_a_link_to_a_file_without_the_theorem_is_refused(self):
        other_file = next(file for file in sorted((self.folder / MOVED_FILE).parent.glob("*.lean"))
                          if f"theorem {MOVED_THEOREM}" not in file.read_text())
        other_name = str(other_file.relative_to(self.folder))
        self.change(self.page, self.entry, self.entry.replace(MOVED_FILE, other_name))
        self.assert_refused(f"^{MOVED_PAGE}: {other_name} states 0 theorems called {MOVED_THEOREM}$")

    def test_breaking_a_link_to_a_file_that_is_not_there_is_refused(self):
        self.change(self.page, self.entry, self.entry.replace(MOVED_FILE, "Nowhere.lean"))
        self.assert_refused(f"^{MOVED_PAGE}: {MOVED_THEOREM} leads to Nowhere.lean, which is not there$")

    def test_breaking_a_wrong_count_in_the_readme_is_refused(self):
        readme = self.folder / "README.md"
        row = next(proved_pages.COUNTED_PAGE.finditer(readme.read_text()))
        self.change(readme, row[0], f"{row[1]} {int(row[3]) + 1} | {row[4]} |")
        self.assert_refused("^README.md says: ")

    def test_breaking_a_page_missing_from_the_readme_is_refused(self):
        readme = self.folder / "README.md"
        row = next(proved_pages.COUNTED_PAGE.finditer(readme.read_text()))
        self.change(readme, f"{row[0]}\n", "")
        self.assert_refused("^README.md: its table has ")

    def test_neutral_words_around_the_theorems_do_not_count(self):
        self.page.write_text(f"{self.page.read_text()}\nOne more sentence about `{MOVED_FUNCTION}`.\n")
        proved_pages.check_pages(self.folder)

    def test_neutral_writing_pages_that_are_right_changes_nothing(self):
        proved_pages.write_pages(self.folder)
        for page in (self.folder / "README.md", *proved_pages.pages_in_order(self.folder)):
            self.assertEqual(page.read_text(), (PROOFS_FOLDER / page.relative_to(self.folder)).read_text(), page.name)

    def test_inverse_lines_moved_by_a_change_are_put_right_and_come_back(self):
        moved_file = self.folder / MOVED_FILE
        original_page, original_text = self.page.read_text(), moved_file.read_text()
        moved_file.write_text(f"\n{original_text}")
        self.assert_refused("is stated on line")
        proved_pages.write_pages(self.folder)
        proved_pages.check_pages(self.folder)
        self.assertNotEqual(self.page.read_text(), original_page)
        moved_file.write_text(original_text)
        proved_pages.write_pages(self.folder)
        self.assertEqual(self.page.read_text(), original_page)


class WrittenPagesTests(unittest.TestCase):
    """What the pages say, compared with the repository."""

    def setUp(self):
        self.readme = (PROOFS_FOLDER / "README.md").read_text()
        self.pages = proved_pages.pages_in_order(PROOFS_FOLDER)

    def test_derived_the_readme_counts_the_theorems_as_they_are(self):
        suffixes = [Path(link["file"]).suffix for page in self.pages
                    for link in proved_pages.LISTED_THEOREM.finditer(page.read_text())]
        in_lean, in_rocq = suffixes.count(".lean"), suffixes.count(".v")
        self.assertEqual(in_lean + in_rocq, len(proved_pages.expected_theorems(PROOFS_FOLDER)))
        self.assertEqual(re.findall(r"\*\*(\d+) theorems\*\*: (\d+) in Lean\b.*? (\d+) in Rocq\b", self.readme),
                         [(str(in_lean + in_rocq), str(in_lean), str(in_rocq))])
        self.assertEqual(re.findall(r"\| \*\*(\d+)\*\* \| \*\*(\d+)\*\* \|", self.readme), [(str(in_lean), str(in_rocq))])

    def files_of_the_proofs(self):
        return [file for folder in WRITTEN_FOLDERS for suffix in ("*.lean", "*.v")
                for file in (PROOFS_FOLDER / folder).rglob(suffix)]

    def test_derived_no_proof_is_missing_as_the_readme_says(self):
        self.assertIn("without a single `sorry` or `Admitted`", self.readme)
        for file in self.files_of_the_proofs():
            self.assertIsNone(MISSING_PROOF.search(file.read_text()), file.name)

    def test_derived_the_readme_leads_to_the_proofs_of_the_other_signature(self):
        self.assertIn(OTHER_PROOFS, [target for _, target in LINK.findall(self.readme)])

    def test_derived_the_readme_counts_the_lines_as_they_are(self):
        files = [file for file in self.files_of_the_proofs() if TRANSLATION_FOLDER not in file.as_posix()]
        lines = sum(len(file.read_text().splitlines()) for file in files)
        self.assertEqual(re.findall(r"\*\*([\d,]+) lines\*\*", self.readme),
                         [f"{lines // ROUNDED_LINES * ROUNDED_LINES:,}"])

    def test_derived_the_readme_gives_each_page_by_its_title_in_order(self):
        for number, page in enumerate(self.pages, start=1):
            title = page.read_text().splitlines()[0].removeprefix(f"# {number}. ")
            row = re.search(rf"^\| {number} \| \[([^\]]+)\]\(proved/{re.escape(page.name)}\) \|", self.readme,
                            re.MULTILINE)
            self.assertIsNotNone(row, page.name)
            self.assertTrue(title.startswith(row[1].strip("*")), f"{page.name}: {title!r}, {row[1]!r}")

    def test_derived_each_page_ends_with_the_one_before_the_table_and_the_next_one(self):
        names = [page.name for page in self.pages]
        for position, page in enumerate(self.pages):
            targets = [target for _, target in LINK.findall(page.read_text().splitlines()[-1])]
            around = [*names[max(position - 1, 0):position], "../README.md#what-is-proved", *names[position + 1:position + 2]]
            self.assertEqual(targets, around, page.name)

    def test_derived_every_link_leads_to_something_that_is_there(self):
        for page in (*(PROOFS_FOLDER / name for name in PAGES_WITH_LINKS), *self.pages):
            for _, target in LINK.findall(CODE_BLOCK.sub("", page.read_text())):
                if target.startswith("https://"):
                    continue
                name, _, anchor = target.partition("#")
                file = (page.parent / name).resolve() if name else page
                self.assertTrue(file.exists(), f"{page.name}: {target}")
                if anchor and file.suffix == ".md":
                    self.assertIn(anchor, anchors_of(file), f"{page.name}: {target}")

    def test_derived_the_pages_name_every_axiom_and_every_promise_believed(self):
        assumptions = (PROOFS_FOLDER / "ASSUMPTIONS.md").read_text()
        for section in check_proofs.read_theorems(PROOFS_FOLDER).values():
            for statement in section["theorems"]:
                for axiom in check_proofs.allowed_axioms_of(section, statement):
                    self.assertTrue(f"`{axiom}`" in assumptions, axiom)
        for function in self.believed_functions():
            self.assertTrue(f"`{function}`" in assumptions, function)
            self.assertTrue(f"`{function}`" in self.readme, function)

    def believed_functions(self):
        """The functions of the C whose promises are believed, as the proofs list them."""
        text = (PROOFS_FOLDER / "c/proofs/ProgramStandardLibrary.v").read_text()
        promises = re.search(r"Definition standard_library : funspecs := \[([^\]]+)\]", text)[1]
        return [promise.strip().removesuffix("_spec") for promise in promises.split(";")]


if __name__ == "__main__":
    unittest.main()
