(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Every function proved keeps its promise in the library as it is compiled, with one list of promises for all:
   none counts on a promise that is not proved here, but for the three of the C standard library. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import ProgramProved VerifBase2b VerifChecksums VerifSha256Words VerifSha256Rounds
  VerifSha256Blocks VerifSha256Compress VerifEngine VerifStream VerifDigest
  VerifAddresses VerifBlocks VerifTweakable VerifMessageDigest VerifChains VerifChainWalk VerifWotsC VerifTrees
  VerifSignature VerifVerify VerifStatelessAddresses VerifFors VerifWotsTw VerifXmss VerifHypertree
  VerifStatelessDigest VerifStatelessSignature VerifVerifyStateless VerifShrincsVerify.

#[export] Existing Instance NullExtension.Espec.

Theorem every_function_keeps_its_promise :
  semax_func Vprog every_promise (Genv.globalenv prog) proved_functions proved_promises.
Proof.
  unfold proved_functions, proved_promises.
  let functions := eval cbv [app
    ProgramIndexes.proved_functions ProgramSha256.proved_functions ProgramStream.stream_functions
    ProgramTweakable.tweakable_functions ProgramMessageDigest.message_digest_functions ProgramChains.chains_functions
    ProgramWotsC.wots_c_functions ProgramTrees.trees_functions ProgramSignature.signature_functions
    ProgramVerify.verify_functions ProgramStatelessAddresses.stateless_addresses_functions ProgramFors.fors_functions
    ProgramWotsTw.wots_tw_functions ProgramXmss.xmss_functions ProgramHypertree.hypertree_functions
    ProgramStatelessDigest.stateless_digest_functions ProgramStatelessSignature.stateless_signature_functions
    ProgramVerifyStateless.verify_stateless_functions ProgramShrincsVerify.shrincs_verify_functions] in
    (ProgramIndexes.proved_functions ++ ProgramSha256.proved_functions ++ ProgramStream.stream_functions ++
    ProgramTweakable.tweakable_functions ++ ProgramMessageDigest.message_digest_functions ++
    ProgramChains.chains_functions ++ ProgramWotsC.wots_c_functions ++ ProgramTrees.trees_functions ++
    ProgramSignature.signature_functions ++ ProgramVerify.verify_functions ++
    ProgramStatelessAddresses.stateless_addresses_functions ++ ProgramFors.fors_functions ++
    ProgramWotsTw.wots_tw_functions ++ ProgramXmss.xmss_functions ++ ProgramHypertree.hypertree_functions ++
    ProgramStatelessDigest.stateless_digest_functions ++ ProgramStatelessSignature.stateless_signature_functions ++
    ProgramVerifyStateless.verify_stateless_functions ++ ProgramShrincsVerify.shrincs_verify_functions) in
  let promises := eval cbv [app
    ProgramIndexes.Gprog ProgramSha256.Gprog ProgramStream.stream_promises ProgramTweakable.tweakable_promises
    ProgramMessageDigest.message_digest_promises ProgramChains.chains_promises ProgramWotsC.wots_c_promises
    ProgramTrees.trees_promises ProgramSignature.signature_promises ProgramVerify.verify_promises
    ProgramStatelessAddresses.stateless_addresses_promises ProgramFors.fors_promises ProgramWotsTw.wots_tw_promises
    ProgramXmss.xmss_promises ProgramHypertree.hypertree_promises ProgramStatelessDigest.stateless_digest_promises
    ProgramStatelessSignature.stateless_signature_promises ProgramVerifyStateless.verify_stateless_promises
    ProgramShrincsVerify.shrincs_verify_promises] in
    (ProgramIndexes.Gprog ++ ProgramSha256.Gprog ++ ProgramStream.stream_promises ++
    ProgramTweakable.tweakable_promises ++ ProgramMessageDigest.message_digest_promises ++
    ProgramChains.chains_promises ++ ProgramWotsC.wots_c_promises ++ ProgramTrees.trees_promises ++
    ProgramSignature.signature_promises ++ ProgramVerify.verify_promises ++
    ProgramStatelessAddresses.stateless_addresses_promises ++ ProgramFors.fors_promises ++
    ProgramWotsTw.wots_tw_promises ++ ProgramXmss.xmss_promises ++ ProgramHypertree.hypertree_promises ++
    ProgramStatelessDigest.stateless_digest_promises ++ ProgramStatelessSignature.stateless_signature_promises ++
    ProgramVerifyStateless.verify_stateless_promises ++ ProgramShrincsVerify.shrincs_verify_promises) in
  change (semax_func Vprog every_promise (Genv.globalenv prog) functions promises).
  semax_func_cons body_base_2b.
  semax_func_cons body_wots_tw_message_to_indexes.
  semax_func_cons body_wots_c_constant_sum_indexes.
  semax_func_cons body_rotate_right.
  semax_func_cons body_choose.
  semax_func_cons body_majority.
  semax_func_cons body_big_sigma_zero.
  semax_func_cons body_big_sigma_one.
  semax_func_cons body_small_sigma_zero.
  semax_func_cons body_small_sigma_one.
  semax_func_cons body_temporary_one.
  semax_func_cons body_temporary_two.
  semax_func_cons body_next_word.
  semax_func_cons body_block_word.
  semax_func_cons body_block_words.
  semax_func_cons body_next_sixteen_words.
  semax_func_cons body_eight_rounds.
  semax_func_cons body_sixteen_rounds.
  semax_func_cons body_start_working.
  semax_func_cons body_add_working.
  semax_func_cons body_compress_block.
  semax_func_cons body_sixteen_rounds_of_both.
  semax_func_cons body_compress_two_blocks.
  semax_func_cons body_portable_lanes.
  semax_func_cons body_compress_lane_sequences_of.
  semax_func_cons body_compress_blocks_of.
  semax_func_cons body_copy_state.
  semax_func_cons body_stream_resume.
  semax_func_cons body_stream_init.
  semax_func_cons body_stream_fill_pending.
  semax_func_cons body_stream_update.
  semax_func_cons body_state_to_digest.
  semax_func_cons body_write_be64.
  semax_func_cons body_stream_finalize.
  semax_func_cons body_sha256_of_parts.
  semax_func_cons body_write_be32.
  semax_func_cons body_address_write.
  semax_func_cons body_address_write_wots_c_hash.
  semax_func_cons body_address_write_wots_c_public_key.
  semax_func_cons body_address_write_wots_c_grind.
  semax_func_cons body_address_write_fxmss_tree.
  semax_func_cons body_truncated_digest.
  semax_func_cons body_compress_lane_sequences.
  semax_func_cons body_compress_lanes.
  semax_func_cons body_compress_block_of_engine.
  semax_func_cons body_hash_lanes_from_state.
  semax_func_cons body_hash_from_state.
  semax_func_cons body_hash_engine_init.
  semax_func_cons body_one_block_template.
  semax_func_cons body_tweakable_init.
  semax_func_cons body_f_block.
  semax_func_cons body_h_block.
  semax_func_cons body_grind_block.
  semax_func_cons body_set_chain_step.
  semax_func_cons body_chain_value.
  semax_func_cons body_hash_blocks_of.
  semax_func_cons body_hash_blocks.
  semax_func_cons body_node_hash.
  semax_func_cons body_grind_hash.
  semax_func_cons body_compress_values.
  semax_func_cons body_encode_leaf_position.
  semax_func_cons body_bound_message_init.
  semax_func_cons body_digest_parts.
  semax_func_cons body_outer_digest.
  semax_func_cons body_stateful_message_digest.
  semax_func_cons body_chain_address.
  semax_func_cons body_append_chain.
  semax_func_cons body_sort_longest_walks_first.
  semax_func_cons body_count_walking_chains.
  semax_func_cons body_sorted_step.
  semax_func_cons body_walk_chains.
  semax_func_cons body_remaining_steps.
  semax_func_cons body_wots_c_public_key_from_signature.
  semax_func_cons body_fxmss_root_from_leaf.
  semax_func_cons body_decode_leaf_index.
  semax_func_cons body_decode_stateful.
  semax_func_cons body_stateful_root_from_signature.
  semax_func_cons body_verify_stateful.
  semax_func_cons body_address_write_wots_tw_hash.
  semax_func_cons body_address_write_wots_tw_public_key.
  semax_func_cons body_address_write_xmss_tree.
  semax_func_cons body_address_write_fors_tree.
  semax_func_cons body_address_write_fors_roots.
  semax_func_cons body_parent_hash.
  semax_func_cons body_fors_leaf_indexes.
  semax_func_cons body_fors_parent_blocks.
  semax_func_cons body_fors_public_key_in_tree.
  semax_func_cons body_wots_tw_public_key_in_tree.
  semax_func_cons body_xmss_root_in_tree.
  semax_func_cons body_hypertree_root.
  semax_func_cons body_stateless_message_digest.
  semax_func_cons body_big_endian_value.
  semax_func_cons body_split_stateless_digest.
  semax_func_cons body_decode_stateless.
  semax_func_cons body_verify_stateless.
  semax_func_cons body_decode_signature.
  semax_func_cons body_verify_input_lengths.
  semax_func_cons body_verify_internal.
  semax_func_cons body_engine_is_compiled.
  semax_func_cons body_detail_to_fill.
  semax_func_cons body_shrincs_verify.
Qed.
