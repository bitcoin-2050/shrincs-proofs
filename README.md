# bitcoin2050-shrincs-proofs

Proofs, checked by machine, about the C library and the Rust crate [bitcoin2050-shrincs](https://github.com/bitcoin-2050/shrincs): that they verify signatures as [BIP 363](https://github.com/SHRINCS/shrincs-bip/blob/dfc4508/SHRINCS.md) does, version 0.2.0 (`SHRINCS/shrincs-bip@dfc4508`). Functions proved so far: 42 in both languages, 7 in Rust only, 1 in C only. One specification, written in Lean; the Rust is proved in Lean, the C in Rocq, which reads the Lean text and proves that it is the specification of the C.

`verify_with_engine` in Rust and `shrincs_verify` in C accept exactly the signatures that `shrincs_verify` of the BIP accepts, with state and without, for every key, every context, every message of a length the BIP allows and all bytes given as a signature. Both theorems speak of the portable code; the one about the C says what the function answers when it answers, and that its loops end is read in the code. They are `VerifyEvery.verify_signature_spec` and `VerifShrincsVerify.body_shrincs_verify`.

`verify`, which chooses the engine itself, takes the portable one in the default build of the crate: `VerifyEvery.verify_spec` says the same of it.

[ASSUMPTIONS.md](ASSUMPTIONS.md) lists the proofs, their assumptions and their limits.

## Proved

| Function | Language | Theorem | Axioms |
| --- | --- | --- | --- |
| `indexes::base_2b` | Rust | `ShrincsProofs.Rust.Base2b.base_2b_spec` | `propext`, `Classical.choice`, `Quot.sound` |
| `indexes::wots_tw_message_to_indexes` | Rust | `ShrincsProofs.Rust.Checksums.wots_tw_message_to_indexes_spec` | the same three |
| `indexes::wots_c_constant_sum_indexes` | Rust | `ShrincsProofs.Rust.Checksums.wots_c_constant_sum_indexes_spec` | the same three |
| `sha256_portable::compress_block` | Rust | `ShrincsProofs.Rust.Sha256.compress_block_spec` | the same three |
| `sha256_portable::compress_two_blocks` | Rust | `ShrincsProofs.Rust.Sha256.compress_two_blocks_spec` | the same three |
| `sha256_stream::Sha256Stream::new` | Rust | `ShrincsProofs.Rust.Sha256Stream.new_spec` | the same three |
| `sha256_stream::Sha256Stream::resume` | Rust | `ShrincsProofs.Rust.Sha256Stream.resume_spec` | the same three |
| `sha256_stream::Sha256Stream::update` | Rust | `ShrincsProofs.Rust.Sha256Stream.update_spec` | the same three |
| `sha256_stream::Sha256Stream::finalize` | Rust | `ShrincsProofs.Rust.Sha256Stream.finalize_spec` | the same three |
| `address::Address::wots_c_hash` | Rust | `ShrincsProofs.Rust.Addresses.wots_c_hash_spec` | the same three |
| `address::Address::wots_c_public_key` | Rust | `ShrincsProofs.Rust.Addresses.wots_c_public_key_spec` | the same three |
| `address::Address::wots_c_grind` | Rust | `ShrincsProofs.Rust.Addresses.wots_c_grind_spec` | the same three |
| `address::Address::fxmss_tree` | Rust | `ShrincsProofs.Rust.Addresses.fxmss_tree_spec` | the same three |
| `address::Address::with_chain_index` | Rust | `ShrincsProofs.Rust.Addresses.with_chain_index_spec` | the same three |
| `tweakable::f_block` | Rust | `ShrincsProofs.Rust.TweakableHashes.f_block_spec` | the same three |
| `tweakable::set_chain_step` | Rust | `ShrincsProofs.Rust.TweakableHashes.set_chain_step_spec` | the same three |
| `tweakable::chain_value` | Rust | `ShrincsProofs.Rust.TweakableHashes.chain_value_spec` | the same three |
| `tweakable::TweakableHash::new` | Rust | `ShrincsProofs.Rust.TweakableHashes.new_spec` | the same three |
| `tweakable::TweakableHash::hash_blocks` | Rust | `ShrincsProofs.Rust.TweakableHashes.hash_blocks_spec` | the same three |
| `tweakable::TweakableHash::node_hash` | Rust | `ShrincsProofs.Rust.TweakableHashes.node_hash_spec` | the same three |
| `tweakable::TweakableHash::grind_hash` | Rust | `ShrincsProofs.Rust.TweakableHashes.grind_hash_spec` | the same three |
| `tweakable::TweakableHash::compress_values` | Rust | `ShrincsProofs.Rust.TweakableHashes.compress_values_spec` | the same three |
| `hash_values::hash_value_at` | Rust | `ShrincsProofs.Rust.HashValues.hash_value_at_spec` | the same three |
| `hash_values::hash_values` | Rust | `ShrincsProofs.Rust.HashValues.hash_values_spec` | the same three |
| `hash_values::joined_values` | Rust | `ShrincsProofs.Rust.HashValues.joined_values_spec` | the same three |
| `message_digest::Context::new` | Rust | `ShrincsProofs.Rust.MessageDigest.context_new_spec` | the same three |
| `message_digest::BoundMessage::new` | Rust | `ShrincsProofs.Rust.MessageDigest.bound_new_spec` | the same three |
| `message_digest::encode_leaf_position` | Rust | `ShrincsProofs.Rust.MessageDigest.encode_leaf_position_spec` | the same three |
| `message_digest::stateful_message_digest` | Rust | `ShrincsProofs.Rust.MessageDigest.stateful_message_digest_spec` | the same three |
| `chains::walk_public_chains` | Rust | `ShrincsProofs.Rust.Chains.walk_public_chains_spec` | the same three |
| `wots::wots_c_public_key_from_signature` | Rust | `ShrincsProofs.Rust.WotsC.wots_c_public_key_from_signature_spec` | the same three |
| `trees::fxmss_root_from_leaf` | Rust | `ShrincsProofs.Rust.Fxmss.fxmss_root_from_leaf_spec` | the same three |
| `signature::decode_signature` | Rust | `ShrincsProofs.Rust.Verify.decode_signature_spec` | the same three |
| `verify::PublicKey::from_bytes` | Rust | `ShrincsProofs.Rust.Verify.from_bytes_spec` | the same three |
| `verify::stateful_root_from_signature` | Rust | `ShrincsProofs.Rust.Verify.stateful_root_spec` | the same three |
| `address::Address::wots_tw_hash` | Rust | `ShrincsProofs.Rust.StatelessAddresses.wots_tw_hash_spec` | the same three |
| `address::Address::wots_tw_public_key` | Rust | `ShrincsProofs.Rust.StatelessAddresses.wots_tw_public_key_spec` | the same three |
| `address::Address::xmss_tree` | Rust | `ShrincsProofs.Rust.StatelessAddresses.xmss_tree_spec` | the same three |
| `address::Address::fors_tree` | Rust | `ShrincsProofs.Rust.StatelessAddresses.fors_tree_spec` | the same three |
| `address::Address::fors_roots` | Rust | `ShrincsProofs.Rust.StatelessAddresses.fors_roots_spec` | the same three |
| `message_digest::stateless_message_digest` | Rust | `ShrincsProofs.Rust.StatelessDigest.stateless_message_digest_spec` | the same three |
| `message_digest::split_stateless_digest` | Rust | `ShrincsProofs.Rust.StatelessDigest.split_stateless_digest_spec` | the same three |
| `wots::wots_tw_public_key_from_signature` | Rust | `ShrincsProofs.Rust.WotsTw.wots_tw_public_key_from_signature_spec` | the same three |
| `trees::xmss_root_from_leaf` | Rust | `ShrincsProofs.Rust.Xmss.xmss_root_from_leaf_spec` | the same three |
| `trees::fors_public_key_from_signature` | Rust | `ShrincsProofs.Rust.Fors.fors_public_key_from_signature_spec` | the same three |
| `signature::decode_stateless` | Rust | `ShrincsProofs.Rust.StatelessSignature.decode_stateless_spec` | the same three |
| `verify::hypertree_root` | Rust | `ShrincsProofs.Rust.Hypertree.hypertree_root_spec` | the same three |
| `verify::verify_with_engine` | Rust | `ShrincsProofs.Rust.VerifyEvery.verify_signature_spec` | the same three |
| `verify::verify` | Rust | `ShrincsProofs.Rust.VerifyEvery.verify_spec` | the same three |
| `shrincs_base_2b` | C | `VerifBase2b.body_base_2b` | `Axioms.prop_ext`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`, `Ensembles.Extensionality_Ensembles`, `ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec` |
| `shrincs_wots_tw_message_to_indexes` | C | `VerifChecksums.body_wots_tw_message_to_indexes` | the same six |
| `shrincs_wots_c_constant_sum_indexes` | C | `VerifChecksums.body_wots_c_constant_sum_indexes` | the same six |
| `shrincs_compress_block_portable` | C | `VerifSha256Compress.body_compress_block` | the same six |
| `shrincs_compress_two_blocks_portable` | C | `VerifSha256Compress.body_compress_two_blocks` | the same six |
| `shrincs_stream_init` | C | `VerifStream.body_stream_init` | the same six |
| `shrincs_stream_resume` | C | `VerifStream.body_stream_resume` | the same six |
| `shrincs_stream_update` | C | `VerifStream.body_stream_update` | the same six |
| `shrincs_stream_finalize` | C | `VerifDigest.body_stream_finalize` | the same six |
| `shrincs_sha256_of_parts` | C | `VerifDigest.body_sha256_of_parts` | the same six |
| `shrincs_address_write_wots_c_hash` | C | `VerifAddresses.body_address_write_wots_c_hash` | the same six |
| `shrincs_address_write_wots_c_public_key` | C | `VerifAddresses.body_address_write_wots_c_public_key` | the same six |
| `shrincs_address_write_wots_c_grind` | C | `VerifAddresses.body_address_write_wots_c_grind` | the same six |
| `shrincs_address_write_fxmss_tree` | C | `VerifAddresses.body_address_write_fxmss_tree` | the same six |
| `shrincs_f_block` | C | `VerifTweakable.body_f_block` | the same six |
| `shrincs_set_chain_step` | C | `VerifTweakable.body_set_chain_step` | the same six |
| `shrincs_chain_value` | C | `VerifTweakable.body_chain_value` | the same six |
| `shrincs_tweakable_init` | C | `VerifTweakable.body_tweakable_init` | the same six |
| `shrincs_hash_blocks` | C | `VerifTweakable.body_hash_blocks` | the same six |
| `shrincs_node_hash` | C | `VerifTweakable.body_node_hash` | the same six |
| `shrincs_grind_hash` | C | `VerifTweakable.body_grind_hash` | the same six |
| `shrincs_compress_values` | C | `VerifTweakable.body_compress_values` | the same six |
| `shrincs_encode_leaf_position` | C | `VerifMessageDigest.body_encode_leaf_position` | the same six |
| `shrincs_bound_message_init` | C | `VerifMessageDigest.body_bound_message_init` | the same six |
| `shrincs_stateful_message_digest` | C | `VerifMessageDigest.body_stateful_message_digest` | the same six |
| `shrincs_walk_chains` | C | `VerifChainWalk.body_walk_chains` | the same six |
| `shrincs_wots_c_public_key_from_signature` | C | `VerifWotsC.body_wots_c_public_key_from_signature` | the same six |
| `shrincs_fxmss_root_from_leaf` | C | `VerifTrees.body_fxmss_root_from_leaf` | the same six |
| `shrincs_decode_signature` | C | `VerifShrincsVerify.body_decode_signature` | the same six |
| `shrincs_stateful_root_from_signature` | C | `VerifVerify.body_stateful_root_from_signature` | the same six |
| `shrincs_address_write_wots_tw_hash` | C | `VerifStatelessAddresses.body_address_write_wots_tw_hash` | the same six |
| `shrincs_address_write_wots_tw_public_key` | C | `VerifStatelessAddresses.body_address_write_wots_tw_public_key` | the same six |
| `shrincs_address_write_xmss_tree` | C | `VerifStatelessAddresses.body_address_write_xmss_tree` | the same six |
| `shrincs_address_write_fors_tree` | C | `VerifStatelessAddresses.body_address_write_fors_tree` | the same six |
| `shrincs_address_write_fors_roots` | C | `VerifStatelessAddresses.body_address_write_fors_roots` | the same six |
| `shrincs_stateless_message_digest` | C | `VerifStatelessDigest.body_stateless_message_digest` | the same six |
| `shrincs_split_stateless_digest` | C | `VerifStatelessDigest.body_split_stateless_digest` | the same six |
| `shrincs_fors_public_key_in_tree` | C | `VerifFors.body_fors_public_key_in_tree` | the same six |
| `shrincs_wots_tw_public_key_in_tree` | C | `VerifWotsTw.body_wots_tw_public_key_in_tree` | the same six |
| `shrincs_xmss_root_in_tree` | C | `VerifXmss.body_xmss_root_in_tree` | the same six |
| `shrincs_hypertree_root` | C | `VerifHypertree.body_hypertree_root` | the same six |
| `shrincs_decode_stateless` | C | `VerifStatelessSignature.body_decode_stateless` | the same six |
| `shrincs_verify` | C | `VerifShrincsVerify.body_shrincs_verify` | the same six |

The Rust and the C are proved against one function, whatever the language:

| Function | Read by | Theorem | Rests on |
| --- | --- | --- | --- |
| `shrincs_verify` of the BIP, written for the export | Lean | `ShrincsProofs.Export.shrincsVerify_same`: it is the specification of the Rust | the same three |
| `shrincs_verify` of the BIP, as Lean exports it | Rocq | `SameVerify.the_two_specifications_agree`: on bytes, it is the specification of the C | `definitional UIP`, and no axiom |

`base_2b` turns a hash into the indexes of the chains and leaves a signature opens: every signature goes through it. The WOTS-TW message map adds its checksum, which keeps a forger from moving an index up; the WOTS+C constant sum decides whether a grinding hash is a valid index set. Both decide whether a signature is valid. `compress_block` is SHA-256 on one block, `compress_two_blocks` on two at once: everything else in SHRINCS is made of them. `Sha256Stream`, the stream of the C, hashes a message of any length, given piece by piece. An address says which hash of which key is computed, and the hashes under one key, F, H, H_grind and T of the BIP, are SHA-256 of the key, the address and the input. The proofs of the C are modular: a function that calls another relies on its promise. `LinkingLibrary.every_function_keeps_its_promise` says that every promise made is kept by the library as it is compiled, the small functions that these call included. Three promises are believed instead: those of `memcpy`, `memset` and `memcmp`, whose code belongs to the C standard library. The constants of SHA-256 are read from the memory: `VerifConstants.constants_hold_what_the_specification_says` says that those the source writes are those of FIPS 180-4, and `VerifConstants.constants_are_variables_of_the_program` that they are variables of the library, only read.

## Check it yourself

One command replays every proof from nothing, in Docker. Clone the code beside the proofs, then run it:

```sh
git clone https://github.com/bitcoin-2050/shrincs-proofs
git clone https://github.com/bitcoin-2050/shrincs-rs
git clone https://github.com/bitcoin-2050/shrincs
cd shrincs-proofs && ./reproduce.sh
```

With 10 GB of memory, all of it takes about seven hours, and `./reproduce.sh --quick`, which leaves out the mistakes put in the code, about an hour and a half, the first time included.

It starts with the Rust: its 50 theorems take about six minutes on four cores of a 64-bit ARM processor. It prints a line for each check, then the name of each theorem.

Then comes the C. `./reproduce.sh c --quick` prints this, on one processor:

```text
check                                               result    count                      time
the C, read by clightgen, and its proofs, replayed  passed    47 theorems         43 min 11 s
the specification in Rocq, run on the same vectors  passed    176 vectors          2 min 33 s
the tests of this command itself                    passed    50 tests                    2 s
3 checks in 45 min 46 s: all passed.
```

Without `--quick`, it puts mistakes in the C as well, one at a time, and the proofs must see each of them. With 10 GB of memory, these tests run one after the other: they took five hours and a half, and `./reproduce.sh c` six hours and twenty minutes in all, on a 64-bit ARM processor. For each 10 GB more, one more of them runs at the same time. A check prints its line when it ends: this one stays silent all that time.

The first time, the command also builds the tools, in about half an hour on four cores: they take 10 GB of disk, and the proofs 10 GB of memory. Every tool is at a fixed version, and once they are built, nothing more is downloaded.

- `./reproduce.sh rust` replays the proofs of the Rust alone, and `./reproduce.sh c` those of the C.
- `DOCKER_DEFAULT_PLATFORM=linux/amd64 ./reproduce.sh` runs it on x86-64, and `linux/arm64` on ARM. Docker emulates the processor you do not have. The proofs of the C took 44 minutes on x86-64, emulated on one processor, once the tools were built, which took an hour and three quarters.
- The proofs keep the SHA-256 of each source file they read. The command takes the last commit of the code that has these files, and says which one.
- The proofs of the C use CompCert, by INRIA, free for research, teaching and personal use, not for a commercial one. The command says so before it downloads it.

### Without Docker

You need Lean 4.36.0 with the packages of `lake-manifest.json`, Charon and Aeneas (commit `6aaefc2b`), Rocq 9.2.1 with VST 2.17, CompCert 3.18 and `rocq-lean-import` 0.0.2, and the two repositories of the code beside this one. Lake downloads the packages into `.lake/packages`, and `lake exe cache get` spares you compiling Mathlib:

```sh
python3 tools/check_proofs.py --crate ../shrincs-rs --library ../shrincs --aeneas <folder of Aeneas>
```

It translates the Rust again and compares, refuses a source whose SHA-256 changed, refuses `sorry`, `Admitted` and any axiom not listed, rebuilds everything, replays the Lean proofs with `leanchecker --fresh`, and ends with the list above. It also compares what each theorem says, as Lean and Rocq print it, with [statements](statements), and refuses a changed specification and a proof file that Git does not follow. `python3 -m unittest discover tests` tests the checker itself.

`--crate` alone needs Lean only, `--library` alone Rocq only. The specification passes from one to the other in the file `c/import/specification.txt`: the first exports it from Lean again and refuses a difference, the second gives it to Rocq.

The specification runs too. On the test vectors of the library, made with the reference implementation of the BIP, it must answer as the reference did:

```sh
lake build check_vectors
.lake/build/bin/check_vectors ../shrincs/tests/data/reference-0e04c857.txt ../shrincs/tests/data/isolating-dfc4508.txt
```

The Rocq text runs on the same vectors, once `check_proofs.py` has built it:

```sh
cp -R c/vectors _build/vectors && cd _build/vectors
coqc -Q ../rocq/translation ShrincsC -Q ../rocq/proofs ShrincsProofsC ExtractSpecification.v
ocamlopt specification.mli specification.ml check_vectors.ml -o check_vectors
./check_vectors ../../../shrincs/tests/data/reference-0e04c857.txt ../../../shrincs/tests/data/isolating-dfc4508.txt
```

## Layout

| Folder | What |
| --- | --- |
| `ShrincsProofs/Spec` | the specification, in Lean, and the facts both proofs use |
| `ShrincsProofs/Rust` | the Rust as Aeneas translates it (`Extracted`), and its proofs |
| `c/proofs` | the specification written again in Rocq, and the proofs of the C with VST |
| `c/units` | the file `clightgen` reads: the whole library, untouched |
| `statements` | what each theorem says, printed by Lean and Rocq, and the SHA-256 of the files that define its words |
| `c/vectors` | the program that runs the Rocq specification on the test vectors |
| `ShrincsProofs/Export` | the specification written for the export, with numbers and lists only, and the proof that it is the same function |
| `c/import` | that text as Lean exports it (`specification.txt`), read by Rocq's kernel, and the proof that the specification of the C is the same function |
| `tools` | the checker, and the translation of the Rust |
| `tests` | the tests of the checker, some of which break the code and expect the proofs to fail; `tests/vectors` runs the specification on test vectors |

The proofs of the C use CompCert, by INRIA. The files `clightgen` produces are not kept here.

## License

Copyright 2026 Mounir R'Quiba. MIT: keep the LICENSE file if you reuse this code.

To report a bug or send a change, read [CONTRIBUTING.md](CONTRIBUTING.md) first. Part of [Bitcoin 2050](https://bitcoin2050.org).
