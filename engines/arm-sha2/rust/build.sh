# shellcheck shell=bash disable=SC2034 # tools/translate_rust.sh reads this file and these variables
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# What the translation of the crate built with the feature `arm-sha2` has of its own.
cargo_options=(--target aarch64-apple-darwin --features arm-sha2)
# The instructions are not in the crate: Aeneas leaves them to define, in files of their own.
aeneas_options=(-split-files)
added_functions=("sha256_arm_lanes::_::compress_lanes")
added_sources=(src/arm_hashes.rs src/arm_tweakable.rs src/arm_vectors.rs src/sha256_arm_lanes.rs
    src/whole_constructions.rs src/whole_work.rs)
# It asks the processor which instructions it has: no proof speaks of the answer.
left_out_function=verify::verify
