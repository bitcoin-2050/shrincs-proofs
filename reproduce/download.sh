#!/bin/sh
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# Downloads a file, and refuses it if it is not the one expected.
# Usage: download.sh <address> <SHA-256> <file to write>
set -eu

if [ "$#" -ne 3 ]; then
    echo "usage: $0 <address> <SHA-256> <file to write>" >&2
    exit 2
fi
curl --fail --silent --show-error --location --retry 3 --output "$3.part" "$1"
received=$(sha256sum "$3.part" | cut -d ' ' -f 1)
if [ "$received" != "$2" ]; then
    echo "$1: SHA-256 $received, expected $2" >&2
    exit 1
fi
mv "$3.part" "$3"
