# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Finds, in the history of the code, the last commit that these proofs are about.

The proofs keep the SHA-256 of each source file they read. The code goes on after them: its last commit may have
changed one of these files since. This takes the last commit where every file has the SHA-256 that was kept.
"""

import hashlib
import pathlib
import subprocess


class NoMatchingCode(Exception):
    """No commit of the code has the files that the proofs read."""


def git(folder, *arguments):
    """What Git answers, as bytes: a source file is compared as it is."""
    return subprocess.run(("git", "-C", str(folder), *arguments), capture_output=True, check=True).stdout


def read_digests(digests_file):
    """The files that the proofs read, each with its SHA-256, from a file written by sha256sum."""
    digests = {}
    for line in pathlib.Path(digests_file).read_text(encoding="utf-8").splitlines():
        digest, path = line.split(maxsplit=1)
        digests[path] = digest
    return digests


def has_every_file(repository, commit, digests):
    """Whether each file of the list is in this commit with its SHA-256."""
    for path, digest in digests.items():
        try:
            content = git(repository, "show", f"{commit}:{path}")
        except subprocess.CalledProcessError:
            return False
        if hashlib.sha256(content).hexdigest() != digest:
            return False
    return True


def check_out_matching_code(history, digests_file, folder):
    """Clones `history`, a repository or a bundle of one, into `folder`, at the last commit that the proofs are
    about. Returns the commit."""
    digests = read_digests(digests_file)
    # The commit is chosen below, and Git's advice on a commit without a branch, or on the name of the first branch,
    # is not for the reader here.
    subprocess.run(("git", "-c", "advice.detachedHead=false", "-c", "init.defaultBranch=main", "clone", "--quiet",
                    "--no-checkout", str(history), str(folder)), check=True)
    for commit in git(folder, "rev-list", "HEAD").decode().split():
        if has_every_file(folder, commit, digests):
            git(folder, "checkout", "--quiet", commit)
            return commit
    raise NoMatchingCode(f"{history}: no commit has the files of {digests_file} with their SHA-256. The code may be "
                         "older than the proofs: update it.")
