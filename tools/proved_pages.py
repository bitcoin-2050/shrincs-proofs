#!/usr/bin/env python3
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Checks the pages of proved/ and the table of the README against theorems.json and the files of the proofs.

Each theorem of theorems.json is on one page, once, beside the function it is about. Its link leads to the line where
it is stated. The table of the README counts the theorems of each page.

    python3 tools/proved_pages.py           names the first difference
    python3 tools/proved_pages.py --write   puts the lines of the links and the counts right

It reads text only: Lean and Rocq are not called. Whether the theorems are proved is the work of check_proofs.py.
"""

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

PROOFS_FOLDER = Path(__file__).resolve().parent.parent
PAGES_FOLDER = "proved"

# In a cell of a table: the function between backquotes, then the link to its theorem. A theorem that is about no
# function of the code stands alone.
LISTED_THEOREM = re.compile(
    r"(?:`(?P<function>[^`]+)`<br>)?\[(?P<name>[\w']+)\]\(\.\./(?P<file>[\w/.-]+)#L(?P<line>\d+)\)")
# A line of the table of the README: its number, the link to the page, what the block does, and the two counts.
COUNTED_PAGE = re.compile(r"^(\| \d+ \| \[[^\]]+\]\(proved/([\w.-]+)\) \| .* \|) (\d+) \| (\d+) \|$", re.MULTILINE)
COUNTED_TOTAL = re.compile(r"^(\| \| \| \*\*Theorems\*\* \|) \*\*(\d+)\*\* \| \*\*(\d+)\*\* \|$", re.MULTILINE)

STATED_THEOREM = re.compile(r"^(?:@\[[^\]]*\] )?(?:public )?(?:theorem|lemma|Theorem|Lemma|Corollary) ([\w.']+)")
LEAN_SUFFIX, ROCQ_SUFFIX = ".lean", ".v"


class PageError(Exception):
    """What a page says is not what the proofs say."""


def theorems_stated_in(file):
    """The line of each theorem that the file states, by its full name: in Lean the namespaces that are open come
    first, in Rocq the name of the file."""
    lines_of_theorems = {}
    open_namespaces = []
    for line_number, line in enumerate(file.read_text().splitlines(), start=1):
        if file.suffix == LEAN_SUFFIX:
            words = line.split()
            if words[:1] == ["namespace"]:
                open_namespaces.append(words[1])
            elif words[:1] == ["end"] and words[1:] == open_namespaces[-1:]:
                open_namespaces.pop()
        stated = STATED_THEOREM.match(line)
        if stated:
            prefixes = open_namespaces if file.suffix == LEAN_SUFFIX else [file.stem]
            lines_of_theorems[".".join([*prefixes, stated[1]])] = line_number
    return lines_of_theorems


def expected_theorems(proofs_folder):
    """Each theorem of theorems.json with its function, or with none for those that join the proofs of the C. The crate
    built with an engine on the instructions of a processor has a list of its own, in the folder of the engine."""
    lists = [proofs_folder / "theorems.json", *sorted(proofs_folder.glob("engines/*/theorems.json"))]
    sections = [section for theorems_file in lists for section in json.loads(theorems_file.read_text()).values()]
    theorems = []
    for section in sections:
        theorems += [(statement["function"], statement["theorem"]) for statement in section["theorems"]]
        theorems += [(None, theorem) for theorem in section.get("joined_by", [])]
    return theorems


def pages_in_order(proofs_folder):
    """Their names start with their number."""
    return sorted((proofs_folder / PAGES_FOLDER).glob("*.md"), key=lambda page: int(page.name.split("-")[0]))


def theorem_of_link(proofs_folder, page_name, link):
    """The full name of the theorem that a link names, and the line where its file states it."""
    file = proofs_folder / link["file"]
    if not file.is_file():
        raise PageError(f"{page_name}: {link['name']} leads to {link['file']}, which is not there")
    places = [(theorem, line) for theorem, line in theorems_stated_in(file).items()
              if theorem.endswith(f".{link['name']}")]
    if len(places) != 1:
        raise PageError(f"{page_name}: {link['file']} states {len(places)} theorems called {link['name']}")
    return places[0]


def theorems_of_page(proofs_folder, page):
    """Each theorem that the page lists, with its function. Every link leads to the line of its theorem."""
    theorems = []
    for link in LISTED_THEOREM.finditer(page.read_text()):
        theorem, line = theorem_of_link(proofs_folder, page.name, link)
        if int(link["line"]) != line:
            raise PageError(f"{page.name}: {link['name']} is stated on line {line} of {link['file']}, "
                            f"and the link leads to line {link['line']}")
        theorems.append((link["function"], theorem))
    return theorems


def counts_of_page(page):
    """How many theorems it lists, those of Lean then those of Rocq."""
    suffixes = Counter(Path(link["file"]).suffix for link in LISTED_THEOREM.finditer(page.read_text()))
    return suffixes[LEAN_SUFFIX], suffixes[ROCQ_SUFFIX]


def check_theorems(proofs_folder):
    """Every theorem is listed once, beside its function, and nothing else is."""
    listed = Counter(theorem for page in pages_in_order(proofs_folder)
                     for theorem in theorems_of_page(proofs_folder, page))
    expected = Counter(expected_theorems(proofs_folder))
    for (function, theorem), count in ((expected - listed) + (listed - expected)).items():
        about = f"{theorem}, about {function}," if function else theorem
        pair = (function, theorem)
        raise PageError(f"{about} is listed {listed[pair]} times in {PAGES_FOLDER}/, and {expected[pair]} times in "
                        f"theorems.json: {count} too {'many' if listed[pair] > expected[pair] else 'few'}")


def readme_with_counts(proofs_folder):
    """The README, its table counted again."""
    counts = {page.name: counts_of_page(page) for page in pages_in_order(proofs_folder)}
    readme = (proofs_folder / "README.md").read_text()
    names_in_table = [row[2] for row in COUNTED_PAGE.finditer(readme)]
    if names_in_table != list(counts):
        raise PageError(f"README.md: its table has {', '.join(names_in_table)}, and {PAGES_FOLDER}/ has "
                        f"{', '.join(counts)}")
    totals = [sum(column) for column in zip(*counts.values())]
    readme = COUNTED_PAGE.sub(lambda row: "{} {} | {} |".format(row[1], *counts[row[2]]), readme)
    return COUNTED_TOTAL.sub(lambda row: "{} **{}** | **{}** |".format(row[1], *totals), readme)


def check_pages(proofs_folder):
    check_theorems(proofs_folder)
    written_lines = (proofs_folder / "README.md").read_text().splitlines()
    for written, counted in zip(written_lines, readme_with_counts(proofs_folder).splitlines()):
        if written != counted:
            raise PageError(f"README.md says: {written}\nand the pages: {counted}")


def write_pages(proofs_folder):
    """Puts the line of each link right, then the counts of the README."""
    for page in pages_in_order(proofs_folder):
        def with_its_line(link, page_name=page.name):
            _, line = theorem_of_link(proofs_folder, page_name, link)
            return f"{link[0].rpartition('#L')[0]}#L{line})"
        page.write_text(LISTED_THEOREM.sub(with_its_line, page.read_text()))
    (proofs_folder / "README.md").write_text(readme_with_counts(proofs_folder))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true", help="put the lines of the links and the counts right")
    options = parser.parse_args()
    try:
        if options.write:
            write_pages(PROOFS_FOLDER)
        check_pages(PROOFS_FOLDER)
    except PageError as error:
        print(error, file=sys.stderr)
        return 1
    print(f"{len(expected_theorems(PROOFS_FOLDER))} theorems, each listed once in {PAGES_FOLDER}/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
