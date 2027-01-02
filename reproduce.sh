#!/bin/sh
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# Replays the proofs from nothing, and prints one line for each check and the list of the theorems. It ends with
# status 0 only if all the checks passed.
#
#   ./reproduce.sh          the proofs of the Rust, then those of the C, in Docker
#   ./reproduce.sh rust     those of the Rust only: CompCert is not needed
#   ./reproduce.sh c        those of the C only
#   ./reproduce.sh --quick  without the tests that need a prover, most of which put a mistake in the code
#   ./reproduce.sh rust --engine x86-sha-ni   the Rust, then the same crate built with its engine on these instructions
#                           (arm-sha2 for those of 64-bit Arm, x86-avx2 for AVX2)
#
# CRATE and LIBRARY are the folders of the code the proofs speak of: ../shrincs-rs and ../shrincs unless they are
# given.
# DOCKER_RUN_OPTIONS="--cpus 4 --memory 10g" limits the containers. The proofs need 10 GB of memory.
#
# The full output of each check goes to the folder reproduce-results. What is run is in reproduce/checks.py, the
# tools and their versions are in reproduce/Dockerfile.
set -eu
start_folder=$(pwd)
cd "$(dirname "$0")"
folder_of() {
    (cd "$start_folder" 2> /dev/null && cd "$1" 2> /dev/null && pwd) || {
        echo "There is no folder $1: clone the code beside the proofs, or give its place in CRATE and LIBRARY." >&2
        exit 1
    }
}
crate=$(folder_of "${CRATE:-$(pwd)/../shrincs-rs}")
library=$(folder_of "${LIBRARY:-$(pwd)/../shrincs}")
image=bitcoin2050-shrincs-proofs
results=reproduce-results

case ${1:-} in
    rust | c)
        languages=$1
        shift
        ;;
    *) languages="rust c" ;;
esac
case "$languages: $* " in
    rust:*) ;;
    *" --engine"[\ =]*)
        echo "--engine is about the Rust: ./reproduce.sh rust --engine <name>" >&2
        exit 2
        ;;
esac

build_image() {
    echo "Building the image of the tools, $1. The first time takes long: see README.md."
    if ! docker build --tag "$image-$1" --target "$1" --file reproduce/Dockerfile . > "$results/image-$1.txt" 2>&1; then
        tail -n 30 "$results/image-$1.txt" >&2
        echo "The image could not be built. The full output is in $results/image-$1.txt." >&2
        return 1
    fi
}

# The container is given the code, runs without a network, and is removed whatever happens.
run_checks_of() {
    language=$1
    shift
    # shellcheck disable=SC2086 # the options are several words
    container=$(docker create --network none --init ${DOCKER_RUN_OPTIONS:-} "$image-$language" "$@")
    trap 'docker rm --force "$container" > /dev/null' EXIT
    trap 'exit 130' INT TERM
    docker cp "$results/crate.bundle" "$container:/crate.bundle" > /dev/null
    docker cp "$results/library.bundle" "$container:/library.bundle" > /dev/null
    status=0
    docker start --attach "$container" || status=$?
    docker cp "$container:/results/." "$results" > /dev/null
    docker rm --force "$container" > /dev/null
    trap - EXIT INT TERM
    return "$status"
}

# The history of the code goes in, not the files of today: the proofs find in it the last commit they are about.
bundle() {
    git -C "$1" bundle create --quiet - HEAD > "$2" || {
        echo "$1 is not a clone of the code: git clone it." >&2
        exit 1
    }
}

rm -rf "$results"
mkdir "$results"
bundle "$crate" "$results/crate.bundle"
bundle "$library" "$results/library.bundle"
case $languages in
    *c*)
        echo "The proofs of the C use CompCert, by INRIA. It is free for research, teaching and personal use, not for"
        echo "a commercial one: https://compcert.org/doc/LICENSE.txt. This script is about to download and compile it."
        echo "To replay only the proofs of the Rust, which do without it: ./reproduce.sh rust"
        echo
        ;;
esac
final_status=0
for language in $languages; do
    build_image "$language"
    run_checks_of "$language" "$@" || final_status=$?
    echo
done
exit "$final_status"
