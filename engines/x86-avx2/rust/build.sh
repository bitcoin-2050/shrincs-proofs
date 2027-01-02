# shellcheck shell=bash disable=SC2034 # tools/translate_rust.sh reads this file and these variables
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# What the translation of the crate built with the feature `x86-avx2`, which turns `x86-sha-ni` on, has of its own.
cargo_options=(--target x86_64-unknown-linux-gnu --features x86-avx2)
# The instructions are not in the crate: Aeneas leaves them to define, in files of their own.
aeneas_options=(-split-files)
added_functions=("sha256_x86_lanes::_::compress_lanes")
added_sources=(src/avx2_hashes.rs src/avx2_lanes.rs src/avx2_tweakable.rs src/avx2_vectors.rs src/instruction_lanes.rs
    src/sha256_portable_lanes.rs src/sha256_x86_lanes.rs src/whole_constructions.rs src/whole_work.rs)
# It asks the processor which instructions it has: no proof speaks of the answer.
left_out_function=verify::verify
