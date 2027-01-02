# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
#
# What ../reproduce.sh runs in, in two images: `rust` has Lean, its packages, Charon and Aeneas; `c` has Rocq, VST,
# CompCert and the plugin that reads what Lean exports. Every tool is fixed: by its version and the SHA-256 of its
# file, or by its commit. Once the images are built, nothing more is downloaded.
#
# CompCert, by INRIA, is free for research, teaching and personal use, not for a commercial one.

FROM debian:trixie-slim@sha256:faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979 AS system

# The archive of Debian, as it was on that day.
ARG DEBIAN_DAY=20261220T000000Z
RUN for suite in "debian trixie" "debian trixie-updates" "debian-security trixie-security"; do \
        echo "deb [check-valid-until=no signed-by=/usr/share/keyrings/debian-archive-keyring.gpg]" \
            "http://snapshot.debian.org/archive/${suite% *}/$DEBIAN_DAY ${suite#* } main"; \
    done > /etc/apt/sources.list \
    && rm /etc/apt/sources.list.d/debian.sources \
    && apt-get update \
    && apt-get install --yes --no-install-recommends \
        bzip2 ca-certificates curl g++ gcc git libc6-dev libgmp-dev make patch perl pkg-config python3 unzip zstd \
    && rm -rf /var/lib/apt/lists/*
COPY reproduce/download.sh /usr/local/bin/download

# The proofs of the Rust.

FROM system AS rust
ARG TARGETARCH
ENV ELAN_HOME=/opt/elan RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo
ENV PATH=/opt/lean/bin:/opt/cargo/bin:$PATH

RUN case $TARGETARCH in \
        arm64) name=lean-4.37.1-linux_aarch64 sha256=58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f ;; \
        amd64) name=lean-4.37.1-linux sha256=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1 ;; \
    esac \
    && download "https://github.com/leanprover/lean4/releases/download/v4.37.1/$name.tar.zst" "$sha256" /lean.tar.zst \
    && mkdir /opt/lean && tar --extract --zstd --file /lean.tar.zst --directory /opt/lean --strip-components 1 \
    && rm /lean.tar.zst

# The nightly version of Rust that Charon reads the crate with, and its standard library for the two systems that the
# engines on the instructions of a processor are translated for. Neither is run: any processor can read them.
RUN case $TARGETARCH in \
        arm64) name=aarch64 sha256=62688ed6e38d7331725d3d7d6029811188350be85d74f07f6edf22929a8a9125 ;; \
        amd64) name=x86_64 sha256=dd881cd289f588cae10e098b675fe77e2dc66cba7246a2ef2381f33a0f363c13 ;; \
    esac \
    && download "https://static.rust-lang.org/rustup/archive/1.29.4/$name-unknown-linux-gnu/rustup-init" "$sha256" \
        /rustup-init \
    && chmod +x /rustup-init \
    && /rustup-init -y --no-modify-path --profile minimal --default-toolchain nightly-2026-11-25 \
        --component rustc-dev --component llvm-tools --component rust-src \
        --target x86_64-unknown-linux-gnu --target aarch64-apple-darwin \
    && rm /rustup-init

# Charon and Aeneas, as their authors built them from the commit e70d34ee. The Lean library of Aeneas comes from the
# next commit, 5a1b6eb7, the one for Lean 4.37.1, of which they published no build. Between the two, the programs
# differ by one word, added to the reserved words of Lean: `assertInstancesCommuteLiftImpl`.
RUN case $TARGETARCH in \
        arm64) name=aarch64 sha256=252e541d1ae72f79284dbca8afce8774b3f93eb5847c4cdc3be929ea03c62090 ;; \
        amd64) name=x86_64 sha256=502229a28cd1fe4fc271c33c68d1ef92234e277473235d4925d3a2143160bb6a ;; \
    esac \
    && download "https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.25-e70d34e/aeneas-linux-$name.tar.gz" \
        "$sha256" /aeneas.tar.gz \
    && mkdir /opt/aeneas && tar --extract --gzip --file /aeneas.tar.gz --directory /opt/aeneas \
    && rm /aeneas.tar.gz

# The packages of lake-manifest.json, at its commits, and the parts of Mathlib that Aeneas asks for, already compiled: the
# replay checks them again.
COPY lakefile.toml lake-manifest.json lean-toolchain /proofs/
COPY reproduce/fetch_mathlib.sh /fetch_mathlib.sh
WORKDIR /proofs
RUN lake resolve-deps && /fetch_mathlib.sh .lake/packages/aeneas/backends/lean && lake build aeneas

COPY . /proofs
# Then the parts that these proofs ask for.
RUN /fetch_mathlib.sh .
RUN git config --global --add safe.directory '*' && mkdir /results /work
ENV CARGO_NET_OFFLINE=true PYTHONDONTWRITEBYTECODE=1
ENTRYPOINT ["python3", "reproduce/checks.py", "--language", "rust", "--results", "/results", "--work", "/work", \
    "--crate", "/crate.bundle", "--library", "/library.bundle", "--aeneas", "/opt/aeneas"]

# The proofs of the C.

FROM system AS c
ARG TARGETARCH
ENV OPAMROOT=/opt/opam OPAMROOTISOK=1 OPAMYES=1 OPAMJOBS=3
ENV PATH=/opt/opam/proofs/bin:$PATH

RUN case $TARGETARCH in \
        arm64) name=arm64 sha256=8b24ef2f3f44a31763f54878454fb52afa1f2db7e00abed58b8d4e7ee7e290a6 ;; \
        amd64) name=x86_64 sha256=b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d ;; \
    esac \
    && download "https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-$name-linux" "$sha256" \
        /usr/local/bin/opam \
    && chmod +x /usr/local/bin/opam

# The lists of packages, at two commits: they fix the version and the SHA-256 of everything opam downloads.
RUN for list in ocaml/opam-repository/efae7b2623e768dfcd0d068e97e752f164e2d1c5 \
            rocq-prover/opam/39ff49be3a18fbb4e1b482004f793b3d7c026a0d; do \
        repository=${list%/*} commit=${list##*/} \
        && mkdir -p "/opt/lists/$repository" \
        && curl --fail --silent --show-error --location "https://github.com/$repository/archive/$commit.tar.gz" \
            | tar --extract --gzip --directory "/opt/lists/$repository" --strip-components 1 || exit 1; \
    done
RUN opam init --bare --disable-sandboxing --no-setup default /opt/lists/ocaml/opam-repository \
    && opam repository add --set-default rocq-released /opt/lists/rocq-prover/opam/released \
    && opam switch create proofs ocaml-base-compiler.4.14.2
RUN opam install coq.9.2.1 && opam clean
# CompCert, then VST: the longest part, about twelve minutes on four processors.
RUN opam install coq-compcert.3.18 && opam clean
RUN opam install coq-vst.2.17 && opam clean
# By which Rocq reads a text exported by Lean, to prove that both languages have the same specification.
RUN opam install rocq-lean-import.0.0.2 && opam clean

COPY . /proofs
WORKDIR /proofs
RUN git config --global --add safe.directory '*' && mkdir /results /work
ENV PYTHONDONTWRITEBYTECODE=1
ENTRYPOINT ["python3", "reproduce/checks.py", "--language", "c", "--results", "/results", "--work", "/work", \
    "--crate", "/crate.bundle", "--library", "/library.bundle"]
