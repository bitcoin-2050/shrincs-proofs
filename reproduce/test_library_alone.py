# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The tests of library_alone.py."""

import pathlib
import tempfile
import unittest

import library_alone

MANIFEST = '''[package]
name = "a-crate"

[dependencies]
# None.

[dev-dependencies]
# For the tests.
sha2 = "0.10"
a-crate = { path = ".", features = ["fast"] }

[features]
fast = []
'''
WITHOUT_THE_TESTS = '''[package]
name = "a-crate"

[dependencies]
# None.

[features]
fast = []
'''
ON_ONE_SYSTEM = '''
[target.'cfg(windows)'.{table}]
winapi-util = "0.1"
'''


class LibraryAlone(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.crate = pathlib.Path(folder.name)
        self.write("Cargo.toml", MANIFEST)
        self.write("Cargo.lock", "version = 4\n")
        self.write("lib.rs", "// the library\n")

    def write(self, name, text):
        (self.crate / name).write_text(text, encoding="utf-8")

    def manifest(self):
        return (self.crate / "Cargo.toml").read_text(encoding="utf-8")

    def test_passing_the_dependencies_of_the_tests_are_taken_out(self):
        library_alone.leave_the_library_alone(self.crate)
        self.assertEqual(self.manifest(), WITHOUT_THE_TESTS)
        self.assertFalse((self.crate / "Cargo.lock").exists())

    def test_breaking_a_library_with_a_dependency_is_refused(self):
        self.write("Cargo.toml", MANIFEST.replace("# None.", 'sha2 = "0.10"'))
        with self.assertRaisesRegex(library_alone.LibraryHasDependencies, 'the library needs sha2 = "0.10"'):
            library_alone.leave_the_library_alone(self.crate)

    def test_passing_the_dependencies_of_the_tests_on_one_system_are_taken_out(self):
        self.write("Cargo.toml", MANIFEST + ON_ONE_SYSTEM.format(table="dev-dependencies"))
        library_alone.leave_the_library_alone(self.crate)
        self.assertEqual(self.manifest(), WITHOUT_THE_TESTS + "\n")

    def test_breaking_a_library_with_a_dependency_on_one_system_is_refused(self):
        for table in ("dependencies", "build-dependencies"):
            self.write("Cargo.toml", MANIFEST + ON_ONE_SYSTEM.format(table=table))
            with self.assertRaisesRegex(library_alone.LibraryHasDependencies, 'the library needs winapi-util = "0.1"'):
                library_alone.leave_the_library_alone(self.crate)

    def test_neutral_the_source_files_are_not_touched(self):
        library_alone.leave_the_library_alone(self.crate)
        self.assertEqual((self.crate / "lib.rs").read_text(encoding="utf-8"), "// the library\n")

    def test_inverse_a_crate_whose_tests_need_nothing_is_left_as_it_is(self):
        self.write("Cargo.toml", WITHOUT_THE_TESTS)
        library_alone.leave_the_library_alone(self.crate)
        self.assertEqual(self.manifest(), WITHOUT_THE_TESTS)

    def test_derived_a_list_at_the_end_of_the_manifest_is_taken_out_too(self):
        self.write("Cargo.toml", '[package]\nname = "a-crate"\n\n[dev-dependencies]\nsha2 = "0.10"')
        library_alone.leave_the_library_alone(self.crate)
        self.assertEqual(self.manifest(), '[package]\nname = "a-crate"\n\n')


if __name__ == "__main__":
    unittest.main()
