#!/bin/bash
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# Translates the proved functions of the Rust crate to Lean, with Charon and Aeneas, and writes the
# SHA-256 digests of the sources that were read. The proofs of ShrincsProofs/Rust speak of this
# translation and of nothing else. It is that of the default build, whose only engine is the portable one. In the folder
# where the checker puts the proofs of another build, rust/build.sh says what is different.
#
# Usage: translate_rust.sh <folder of the crate> <folder of Aeneas> <build folder> [<output folder>]
#   The output folder is ShrincsProofs/Rust/Extracted by default; check_proofs.py gives another one to
#   compare the two.
#   CARGO_RUNNER  a command put before cargo (a memory guard, for example); empty by default.
#   RUSTUP_HOME   where the nightly of Charon is installed.
set -euo pipefail

if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo "usage: $0 <folder of the crate> <folder of Aeneas> <build folder> [<output folder>]" >&2
    exit 2
fi

crate_folder=$(cd "$1" && pwd)
aeneas_folder=$(cd "$2" && pwd)
mkdir -p "$3"
build_folder=$(cd "$3" && pwd)
proofs_folder=$(cd "$(dirname "$0")/.." && pwd)
output_folder=${4:-$proofs_folder/ShrincsProofs/Rust/Extracted}
mkdir -p "$output_folder"
output_folder=$(cd "$output_folder" && pwd)
read -r -a cargo_runner <<<"${CARGO_RUNNER:-env}"

# The functions translated, and the files that hold them.
translated_functions=(
    indexes::base_2b
    indexes::wots_tw_message_to_indexes
    indexes::wots_c_constant_sum_indexes
    sha256_portable::compress_block
    sha256_portable::compress_two_blocks
    "sha256_stream::_::new"
    "sha256_stream::_::resume"
    "sha256_stream::_::update"
    "sha256_stream::_::finalize"
    "tweakable::_::new"
    "tweakable::_::hash_blocks"
    "tweakable::_::node_hash"
    "tweakable::_::grind_hash"
    "tweakable::_::compress_values"
    tweakable::f_block
    tweakable::set_chain_step
    tweakable::chain_value
    "address::_::wots_c_hash"
    "address::_::wots_c_public_key"
    "address::_::wots_c_grind"
    "address::_::fxmss_tree"
    "address::_::with_chain_index"
    "message_digest::_::new"
    message_digest::stateful_message_digest
    message_digest::encode_leaf_position
    chains::walk_public_chains
    wots::wots_c_public_key_from_signature
    trees::fxmss_root_from_leaf
    verify::verify_with_engine
    verify::verify
)
translated_sources=(src/address.rs src/chains.rs src/engine.rs src/hash_values.rs src/indexes.rs src/message_digest.rs
    src/params.rs src/sha256_portable.rs src/sha256_stream.rs src/signature.rs src/trees.rs src/tweakable.rs
    src/verify.rs src/wots.rs)

cargo_options=()
aeneas_options=()
added_functions=()
added_sources=()
left_out_function=
if [ -f "$proofs_folder/rust/build.sh" ]; then
    # shellcheck source=/dev/null # one for each build
    . "$proofs_folder/rust/build.sh"
fi
translated_sources+=(${added_sources[@]+"${added_sources[@]}"})

start_from_options=()
functions_read=()
for function_name in "${translated_functions[@]}" ${added_functions[@]+"${added_functions[@]}"}; do
    if [ "$function_name" != "$left_out_function" ]; then
        start_from_options+=(--start-from "bitcoin2050_shrincs::$function_name")
        functions_read+=("$function_name")
    fi
done

cd "$crate_folder"
intermediate_file=$build_folder/crate.llbc
CARGO_TARGET_DIR=$build_folder/target RUSTUP_TOOLCHAIN=nightly-2026-11-25 \
    "${cargo_runner[@]}" "$aeneas_folder/charon" cargo --preset=aeneas "${start_from_options[@]}" \
    --dest-file "$intermediate_file" -- --lib ${cargo_options[@]+"${cargo_options[@]}"}
# In a folder of its own: nothing of an earlier translation is taken for this one.
written_folder=$build_folder/written
rm -rf "$written_folder"
mkdir "$written_folder"
"$aeneas_folder/aeneas" -backend lean -namespace bitcoin2050_shrincs -use-lean-modules false \
    -no-progress-bar -warnings-as-errors ${aeneas_options[@]+"${aeneas_options[@]}"} -dest "$written_folder" \
    "$intermediate_file"

# A translation in several files names each of them as if they were in a folder of their own. The templates of what is
# left to define are not copied: the definitions are in the files that take their place.
for written_file in "$written_folder"/*.lean; do
    case $written_file in
        *_Template.lean) ;;
        *) sed 's/^import Crate\./import ShrincsProofs.Rust.Extracted./' "$written_file" \
            >"$output_folder/$(basename "$written_file")" ;;
    esac
done
shasum -a 256 "${translated_sources[@]}" >"$proofs_folder/rust/translated-sources.sha256"
echo "translated: ${functions_read[*]} from ${translated_sources[*]}"
