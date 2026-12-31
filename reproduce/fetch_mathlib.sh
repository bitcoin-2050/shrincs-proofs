#!/bin/sh
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# fetch_mathlib.sh <folder>...: downloads, already compiled, the parts of Mathlib that the Lean files of these folders
# import. Without them, Lean compiles these parts itself, for hours; all of Mathlib would take five more gigabytes.
set -eu
parts=$(grep --recursive --no-filename --only-matching --extended-regexp '^(public )?import Mathlib[A-Za-z0-9_.]*' \
    --include '*.lean' --exclude-dir .lake "$@" | sed 's/.*import //' | sort -u)
# What is downloaded is unpacked beside the sources, and not kept twice.
MATHLIB_CACHE_DIR=$(mktemp -d)
export MATHLIB_CACHE_DIR
# shellcheck disable=SC2086 # one word for each part
lake exe cache get $parts
rm -rf "$MATHLIB_CACHE_DIR"
# It fails if one of them is still to compile.
# shellcheck disable=SC2086
lake build --no-build $parts
