(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The cut of a signature without state in C (src/signature.h): a pointer that walks over 5,776 bytes. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import ProgramFors ProgramHypertree ProgramStatelessSignature ChainOrder.
Local Open Scope Z_scope.

(* Pairs of pointers while they are written: the first `done` are there. *)
Definition pairs_written (pair : Z -> val * val) (done count : Z) : list (val * val) :=
  map pair (upto done) ++ Zrepeat (Vundef, Vundef) (count - done).

Lemma pairs_written_length : forall pair done count, 0 <= done <= count -> Zlength (pairs_written pair done count) = count.
Proof.
  intros pair done count inside. unfold pairs_written. rewrite Zlength_app, Zlength_map, upto_length, Zlength_Zrepeat by lia. lia.
Qed.

(* The first pointer of a pair, then the second: the shape two assignments leave. *)
Lemma pairs_written_next : forall (default : Inhabitant (val * val)) pair done count first second, 0 <= done < count ->
  pair done = (first, second) ->
  let half_written := upd_Znth done (pairs_written pair done count) (first, snd (Znth done (pairs_written pair done count))) in
  upd_Znth done half_written (fst (Znth done half_written), second) = pairs_written pair (done + 1) count.
Proof.
  intros default pair done count first second inside pair_is half_written.
  pose proof (pairs_written_length pair done count ltac:(lia)) as same_length.
  assert (first_kept : fst (Znth done half_written) = first)
    by (unfold half_written; rewrite upd_Znth_same by lia; reflexivity).
  rewrite first_kept. unfold half_written. rewrite upd_Znth_twice by lia.
  unfold pairs_written. rewrite upto_next, map_app by lia. cbn [map]. rewrite pair_is.
  assert (written : Zlength (map pair (upto done)) = done) by (rewrite Zlength_map, upto_length; lia).
  rewrite upd_Znth_app2 by (rewrite written, Zlength_Zrepeat; lia). rewrite written, Z.sub_diag.
  replace (count - done) with (1 + (count - (done + 1))) by lia. rewrite <- Zrepeat_app by lia.
  change (Zrepeat (Vundef, Vundef) 1) with [(Vundef, Vundef)].
  rewrite upd_Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia). rewrite <- app_assoc. reflexivity.
Qed.

(* A pointer moved forward. *)
Lemma moved_forward : forall pointer place (bytes : int), isptr pointer ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tuint (offset_val place pointer) (Vint bytes))
  = offset_val (place + Int.unsigned bytes) pointer.
Proof.
  intros pointer place bytes somewhere. destruct pointer; try contradiction. simpl. unfold sem_add_ptr_int. simpl.
  f_equal. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite ptrofs_mul_repr, Z.mul_1_l, Ptrofs.add_assoc, ptrofs_add_repr.
  reflexivity.
Qed.

(* The two pointers of a tree, and those of a layer. *)
Definition fors_pair (first_byte : val) (tree : Z) : val * val :=
  (offset_val (224 * tree) first_byte, offset_val (224 * tree + 16) first_byte).
Definition layer_pair (first_byte : val) (layer : Z) : val * val :=
  (offset_val (704 * layer) first_byte, offset_val (704 * layer + 560) first_byte).

Lemma body_decode_stateless : semax_body Vprog Gprog f_shrincs_decode_stateless decode_stateless_spec.
Proof.
  start_function. rename H into somewhere.
  forward.
  set (trees := fors_pair (offset_val 17 signature_pointer)). set (layers := layer_pair (offset_val 2257 signature_pointer)).
  change (data_at_ view_share t_stateless_signature view)
    with (data_at view_share t_stateless_signature (Vundef, (pairs_written trees 0 10, pairs_written layers 0 5)) view).
  unfold_data_at (data_at view_share t_stateless_signature _ view). cbn [fst snd].
  forward. forward. rewrite moved_forward by exact somewhere. change (1 + Int.unsigned (Int.repr 16)) with 17.
  forward_for_simple_bound 10 (EX done : Z,
    PROP ()
    LOCAL (temp _cursor (offset_val (17 + 224 * done) signature_pointer); temp _view view)
    SEP (field_at view_share t_stateless_signature (DOT _randomizer) (offset_val 1 signature_pointer) view;
         field_at view_share t_stateless_signature (DOT _fors_trees) (pairs_written trees done 10) view;
         field_at view_share t_stateless_signature (DOT _layers) (pairs_written layers 0 5) view))%assert.
  { entailer!. }
  { rename i into tree, H into inside.
    assert (pair_is : trees tree = (offset_val (17 + 224 * tree) signature_pointer,
        offset_val (17 + 224 * tree + Int.unsigned (Int.repr 16)) signature_pointer)).
    { unfold trees, fors_pair. rewrite !offset_offset_val. change (Int.unsigned (Int.repr 16)) with 16.
      f_equal; f_equal; lia. }
    forward. forward. rewrite moved_forward by exact somewhere. forward. forward.
    change (eval_binop Omul tuint tuint (Vint (Int.repr 16)) (Vint (Int.repr 13))) with (Vint (Int.repr 208)).
    rewrite moved_forward by exact somewhere. change (Int.unsigned (Int.repr 208)) with 208.
    rewrite (pairs_written_next _ trees tree 10 _ _ inside pair_is).
    change (Int.unsigned (Int.repr 16)) with 16. replace (17 + 224 * (tree + 1)) with (17 + 224 * tree + 16 + 208) by lia.
    entailer!. }
  forward_for_simple_bound 5 (EX done : Z,
    PROP ()
    LOCAL (temp _cursor (offset_val (2257 + 704 * done) signature_pointer); temp _view view)
    SEP (field_at view_share t_stateless_signature (DOT _randomizer) (offset_val 1 signature_pointer) view;
         field_at view_share t_stateless_signature (DOT _fors_trees) (pairs_written trees 10 10) view;
         field_at view_share t_stateless_signature (DOT _layers) (pairs_written layers done 5) view))%assert.
  { entailer!. }
  { rename i into layer, H into inside.
    assert (pair_is : layers layer = (offset_val (2257 + 704 * layer) signature_pointer,
        offset_val (2257 + 704 * layer + 560) signature_pointer)).
    { unfold layers, layer_pair. rewrite !offset_offset_val. f_equal; f_equal; lia. }
    forward. forward.
    match goal with |- context [sem_binary_operation' Oadd (tptr tuchar) tuint (offset_val _ signature_pointer) ?size] =>
      change size with (Vint (Int.repr 560)) end.
    rewrite moved_forward by exact somewhere. change (Int.unsigned (Int.repr 560)) with 560. forward. forward.
    change (eval_binop Omul tuint tuint (Vint (Int.repr 16)) (Vint (Int.repr 9))) with (Vint (Int.repr 144)).
    rewrite moved_forward by exact somewhere. change (Int.unsigned (Int.repr 144)) with 144.
    rewrite (pairs_written_next _ layers layer 5 _ _ inside pair_is).
    replace (2257 + 704 * (layer + 1)) with (2257 + 704 * layer + 560 + 144) by lia. entailer!. }
  assert (every_tree : pairs_written trees 10 10 = fors_pointers (offset_val 17 signature_pointer)) by reflexivity.
  assert (every_layer : pairs_written layers 5 5 = layer_pointers (offset_val 2257 signature_pointer)) by reflexivity.
  rewrite every_tree, every_layer. unfold stateless_view_at. entailer!.
Qed.
