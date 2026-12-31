# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Leaves of a crate its library alone, in a copy that will be read without a network.

The library has no dependency. Its tests have some, and Cargo looks for them on crates.io before it builds anything,
even the library. So the copy loses the lists of what the tests need, the one for every system and those for a single
one: the source files are not touched.
"""

import pathlib
import re

# How the name of a table starts when it is for a single system: [target.'cfg(windows)'.dev-dependencies].
ON_ONE_SYSTEM = r"(?:target\..+\.)?"
LINES_OF_THE_TABLE = r"(?:(?!\[).*\n?)*"
TESTS_DEPENDENCIES = re.compile(rf"^\[{ON_ONE_SYSTEM}dev-dependencies\]\n{LINES_OF_THE_TABLE}", re.MULTILINE)
DEPENDENCIES = re.compile(rf"^\[{ON_ONE_SYSTEM}(?:build-)?dependencies\]\n({LINES_OF_THE_TABLE})", re.MULTILINE)


class LibraryHasDependencies(Exception):
    """The library itself needs a package: without a network, Cargo cannot build it."""


def leave_the_library_alone(crate):
    """Takes the dependencies of the tests out of the manifest of the crate, and its lock file with them."""
    manifest = pathlib.Path(crate) / "Cargo.toml"
    text = manifest.read_text(encoding="utf-8")
    needed = [line for section in DEPENDENCIES.findall(text) for line in section.splitlines()
              if line.strip() and not line.startswith("#")]
    if needed:
        raise LibraryHasDependencies(f"{manifest}: the library needs {', '.join(needed)}")
    manifest.write_text(TESTS_DEPENDENCIES.sub("", text), encoding="utf-8")
    (pathlib.Path(crate) / "Cargo.lock").unlink(missing_ok=True)
