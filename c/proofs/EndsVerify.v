(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A call of `shrincs_verify` ends, whatever it is given and whatever the memory holds. The functions are taken from
   those that call nothing to the verification itself. *)

From Stdlib Require Import List Lia ZArith Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsRules EndsChecker EndsBounds EndsBlocks EndsChains.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- The order ---- *)

(* Those that need none of the functions proved by hand. *)
Definition first_functions : list ident :=
  [_memcpy; _memset; _memcmp; _shrincs_detail_to_fill; _shrincs_engine_is_compiled; _shrincs_bound_message_init;
   _shrincs_decode_leaf_index; _shrincs_decode_stateful; _shrincs_decode_stateless; _shrincs_decode_signature;
   _shrincs_add_working; _shrincs_block_word; _shrincs_block_words; _shrincs_rotate_right; _shrincs_small_sigma_one;
   _shrincs_small_sigma_zero; _shrincs_next_word; _shrincs_next_sixteen_words; _shrincs_big_sigma_one;
   _shrincs_choose; _shrincs_temporary_one; _shrincs_big_sigma_zero; _shrincs_majority; _shrincs_temporary_two;
   _shrincs_eight_rounds; _shrincs_sixteen_rounds; _shrincs_start_working; _shrincs_compress_block_portable;
   _shrincs_sixteen_rounds_of_both; _shrincs_compress_two_blocks_portable; _shrincs_copy_state;
   _shrincs_hash_engine_init; _shrincs_verify_input_lengths; _shrincs_write_be64; _shrincs_encode_leaf_position;
   _shrincs_digest_parts; _shrincs_state_to_digest; _shrincs_stream_fill_pending; _shrincs_stream_resume;
   _shrincs_stream_init; _shrincs_write_be32; _shrincs_address_write; _shrincs_address_write_fxmss_tree;
   _shrincs_one_block_template; _shrincs_h_block; _shrincs_wipe_bytes; _shrincs_address_write_wots_c_grind;
   _shrincs_address_write_wots_c_hash; _shrincs_address_write_wots_c_public_key; _shrincs_grind_block;
   _shrincs_remaining_steps; _shrincs_chain_value; _shrincs_count_walking_chains; _shrincs_chain_address;
   _shrincs_f_block; _shrincs_set_chain_step; _shrincs_append_chain; _shrincs_sort_longest_walks_first;
   _shrincs_address_write_fors_roots; _shrincs_address_write_fors_tree; _shrincs_fors_parent_blocks;
   _shrincs_address_write_wots_tw_hash; _shrincs_address_write_wots_tw_public_key; _shrincs_address_write_xmss_tree;
   _shrincs_big_endian_value; _shrincs_split_stateless_digest].

(* Those that need the two that only count: lanes two by two, bits eight by eight. *)
Definition counting_functions : list ident :=
  [_shrincs_compress_lane_sequences_of; _shrincs_compress_blocks_of; _shrincs_compress_block;
   _shrincs_tweakable_init; _shrincs_stream_update; _shrincs_stream_finalize; _shrincs_sha256_of_parts;
   _shrincs_outer_digest; _shrincs_stateful_message_digest; _shrincs_compress_lane_sequences;
   _shrincs_compress_lanes; _shrincs_compress_values; _shrincs_wots_c_constant_sum_indexes;
   _shrincs_fors_leaf_indexes; _shrincs_wots_tw_message_to_indexes; _shrincs_stateless_message_digest].

(* Those that hash several blocks. *)
Definition hashing_functions : list ident :=
  [_shrincs_node_hash; _shrincs_parent_hash; _shrincs_fxmss_root_from_leaf; _shrincs_grind_hash;
   _shrincs_fors_public_key_in_tree; _shrincs_xmss_root_in_tree].

(* Those that walk chains, up to the whole verification. *)
Definition verifying_functions : list ident :=
  [_shrincs_wots_c_public_key_from_signature; _shrincs_stateful_root_from_signature; _shrincs_verify_stateful;
   _shrincs_wots_tw_public_key_in_tree; _shrincs_hypertree_root; _shrincs_verify_stateless; _shrincs_verify_internal;
   _shrincs_verify].

(* ---- What is known, and what is asked ---- *)

Lemma same_known_function : forall first second : known_function, {first = second} + {first <> second}.
Proof. repeat decide equality. Defined.

Definition all_among (wanted known : list known_function) : bool :=
  forallb (fun one => existsb (fun other => proj_sumbool (same_known_function one other)) known) wanted.

Lemma known_among : forall ge known wanted,
  Forall (is_known_to_end ge) known -> all_among wanted known = true -> Forall (is_known_to_end ge) wanted.
Proof.
  intros ge known wanted known_ends says. rewrite Forall_forall in *. intros one is_wanted.
  apply (proj1 (forallb_forall _ _) says) in is_wanted. apply existsb_exists in is_wanted.
  destruct is_wanted as [other [present same]].
  destruct (same_known_function one other) as [same_one |]; [subst other; auto | discriminate same].
Qed.

Lemma known_by_hand : forall ge id called its_limits, holds_the_library ge ->
  (prog_defmap prog)!id = Some (Gfun called) ->
  function_ends ge called (fun arguments _ => Forall (within arguments) its_limits) anything ->
  is_known_to_end ge (id, its_limits).
Proof. intros ge id called its_limits library defined called_ends. exists called. split; [apply (its_functions _ library); exact defined | exact called_ends]. Qed.

Lemma without_limits : forall ge called shows,
  function_ends ge called anything shows -> function_ends ge called (fun arguments _ => Forall (within arguments) []) anything.
Proof.
  intros ge called shows called_ends goal k arguments m call_end _ back.
  apply called_ends; [exact call_end | exact I |]. intros answer m' fewer _. apply back; [exact fewer | exact I].
Qed.

Ltac in_order library functions before := eapply end_in_order_is_right with (3 := before) (order := functions);
  [exact (its_functions _ library) | exact (its_memsets _ library) | vm_compute; reflexivity].
Ltac among known := apply (known_among _ _ _ known); vm_compute; reflexivity.

(* ---- The verification ---- *)

Lemma shrincs_verify_is_known_to_end : forall ge, holds_the_library ge -> is_known_to_end ge (_shrincs_verify, []).
Proof.
  intros ge library.
  eassert (first : Forall (is_known_to_end ge) _) by in_order library first_functions (Forall_nil (is_known_to_end ge)).
  assert (bits : is_known_to_end ge (_shrincs_base_2b, [(4%nat, most_bits_per_value)])).
  { eapply known_by_hand; [exact library | | exact (base_2b_ends ge library)]. vm_compute. reflexivity. }
  assert (lanes : is_known_to_end ge (_shrincs_portable_lanes, [])).
  { eapply known_by_hand; [exact library | | eapply without_limits, portable_lanes_ends; [exact library | among first]].
    vm_compute. reflexivity. }
  eassert (counting : Forall (is_known_to_end ge) _)
    by in_order library counting_functions (Forall_cons _ bits (Forall_cons _ lanes first)).
  assert (hash_lanes : function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest)
    by (apply hash_lanes_from_state_ends; [exact library | among counting]).
  assert (lanes_known : is_known_to_end ge (_shrincs_hash_lanes_from_state, [])).
  { eapply known_by_hand; [exact library | | exact (without_limits _ _ _ hash_lanes)]. vm_compute. reflexivity. }
  pose proof (Forall_cons _ lanes_known (Forall_nil (is_known_to_end ge))) as only_lanes.
  assert (blocks : is_known_to_end ge (_shrincs_hash_blocks, [(2%nat, most_blocks)])).
  { eapply known_by_hand; [exact library | | exact (hash_blocks_ends ge library only_lanes hash_lanes)]. vm_compute. reflexivity. }
  eassert (hashing : Forall (is_known_to_end ge) _) by in_order library hashing_functions (Forall_cons _ blocks counting).
  assert (chains : is_known_to_end ge (_shrincs_walk_chains, [])).
  { eapply known_by_hand; [exact library | | eapply without_limits, walk_chains_ends;
      [exact library | exact only_lanes | among hashing | among hashing | exact hash_lanes]]. vm_compute. reflexivity. }
  eassert (verifying : Forall (is_known_to_end ge) _) by in_order library verifying_functions (Forall_cons _ chains hashing).
  assert (last : Forall (is_known_to_end ge) [(_shrincs_verify, [])]) by among verifying. exact (Forall_inv last).
Qed.

(* In any program that holds the library, and from any place in it: what waits for the answer gets it, if nothing
   stops the run before. *)
Lemma shrincs_verify_ends_anywhere : forall ge, holds_the_library ge ->
  function_ends ge (Internal f_shrincs_verify) anything anything.
Proof.
  intros ge library. destruct (shrincs_verify_is_known_to_end ge library) as [called [named called_ends]].
  assert (defined : (prog_defmap prog)!_shrincs_verify = Some (Gfun (Internal f_shrincs_verify))) by (vm_compute; reflexivity).
  apply (its_functions _ library) in defined. destruct named as [block [symbol pointed_by]].
  destruct defined as [same_block [same_symbol same_pointed_by]]. simpl fst in symbol.
  rewrite symbol in same_symbol. injection same_symbol as same. subst same_block.
  rewrite pointed_by in same_pointed_by. injection same_pointed_by as same. subst called.
  intros goal k arguments m call_end _ back. apply called_ends; [exact call_end | constructor | exact back].
Qed.

(* ---- The library as it is compiled ---- *)

(* Said of any program first: Rocq does not have to open this one. *)
Lemma program_has_its_functions : forall program : Clight.program, has_functions_of program (globalenv program).
Proof.
  intros program id called defined. apply Genv.find_def_symbol in defined. destruct defined as [block [symbol definition]].
  exists block. split; [exact symbol | apply Genv.find_funct_ptr_iff; exact definition].
Qed.

Definition is_no_memset_inside (definition : ident * globdef Clight.fundef type) : bool :=
  match snd definition with Gfun (Internal f) => negb (proj_sumbool (type_eq (type_of_function f) memset_type)) | _ => true end.

Lemma program_memsets_are_outside : forall program : Clight.program,
  forallb is_no_memset_inside (prog_defs program) = true -> memsets_are_outside (globalenv program).
Proof.
  intros program checked pointer called found. apply Genv.find_funct_inversion in found. destruct found as [id defined].
  destruct called as [f | name types answer_type convention]; intros is_memset; [exfalso | eauto 6].
  apply (proj1 (forallb_forall _ _) checked) in defined. unfold is_no_memset_inside in defined. simpl in defined, is_memset.
  destruct (type_eq (type_of_function f) memset_type) as [same | other]; [discriminate defined | exact (other is_memset)].
Qed.

Lemma library_holds_itself : holds_the_library (globalenv prog).
Proof.
  split; [apply program_has_its_functions | apply program_memsets_are_outside; vm_compute; reflexivity | auto].
Qed.

Theorem shrincs_verify_ends : forall memory arguments,
  ends (globalenv prog) (Callstate (Internal f_shrincs_verify) arguments Kstop memory).
Proof.
  intros memory arguments. apply comes_to_nothing_ends.
  apply (shrincs_verify_ends_anywhere _ library_holds_itself); [exact I | exact I |].
  intros answer last _ _. apply comes_later. intros next step. inversion step.
Qed.
