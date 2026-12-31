(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The digest a stateful signature signs (src/message_digest.h): H_msg_sf of the BIP on the message bound to the
   context and to the other root of the key. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ProgramMessageDigest ParameterSizes HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses
  VerifTweakable.
Local Open Scope Z_scope.

Lemma body_encode_leaf_position : semax_body Vprog Gprog f_shrincs_encode_leaf_position encode_leaf_position_spec.
Proof.
  start_function. rename H into height_range, H0 into index_range. change (2 ^ 32) with 4294967296 in index_range.
  parameter_cut_to_its_size.
  change (data_at_ position_share (tarray tuchar 9) position)
    with (data_at position_share (tarray tuchar 9) (Zrepeat Vundef 9) position).
  forward.
  rewrite stored_byte by lia.
  change (upd_Znth 0 (Zrepeat Vundef 9) (Vubyte (Byte.repr height)))
    with (map Vubyte [Byte.repr height] ++ Zrepeat Vundef (9 - 1)).
  rewrite bytes_then_cells by (reflexivity || lia). Intros.
  assert (index_word : Int.unsigned (Int.repr index) = index) by (apply Int.unsigned_repr; rep_lia).
  forward_call (offset_val 1 position, position_share, index).
  { entailer!. simpl. rewrite index_word. reflexivity. }
  sep_apply (bytes_joined position_share [Byte.repr height] (bytes_of (big_endian 8 index)) 1 position eq_refl).
  unfold leaf_position. rewrite bytes_of_app, one_byte by exact height_range.
  entailer!.
Qed.

(* ---- The bound message ---- *)

Lemma bound_cut : forall bound_share (header : list val) (spans : list (val * val)) bound,
  data_at bound_share t_bound_message (header, spans) bound
  = (data_at bound_share (tarray tuchar 2) header (header_of bound)
     * spacer bound_share 2 8 bound * data_at bound_share (tarray t_byte_span 4) spans (spans_of bound))%logic.
Proof.
  intros. unfold header_of, spans_of.
  unfold_data_at (data_at bound_share t_bound_message _ bound).
  rewrite (field_at_data_at _ _ (DOT _prefix)), (field_at_data_at _ _ (DOT _parts)).
  apply pred_ext; cancel.
Qed.

(* The spans written so far, instead of the updates that led to them. *)
Ltac spans_are_now spans :=
  match goal with |- context [data_at _ t_bound_message (_, ?updates) _] => change updates with spans end.

Lemma body_bound_message_init : semax_body Vprog Gprog f_shrincs_bound_message_init bound_message_init_spec.
Proof.
  start_function. rename H into context_short, H0 into root_length.
  cbn [parts_at]. Intros.
  assert_PROP (is_pointer_or_null (part_pointer context) /\ is_pointer_or_null (part_pointer root)
      /\ is_pointer_or_null (part_pointer message)) as pointers.
  { sep_apply (part_at_pointer (part_share context) (part_bytes context) (part_pointer context)).
    sep_apply (part_at_pointer (part_share root) (part_bytes root) (part_pointer root)).
    sep_apply (part_at_pointer (part_share message) (part_bytes message) (part_pointer message)). entailer!. }
  destruct pointers as (context_somewhere & root_somewhere & message_somewhere).
  assert_PROP (field_compatible t_bound_message [] bound) as fits by entailer!.
  change (data_at_ bound_share t_bound_message bound)
    with (data_at bound_share t_bound_message (Zrepeat Vundef 2, Zrepeat (Vundef, Vundef) 4) bound).
  forward. forward.
  forward. forward.
  spans_are_now [(offset_val 0 bound, Vlong (Int64.repr 2)); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef)].
  forward. forward.
  spans_are_now [(offset_val 0 bound, Vlong (Int64.repr 2)); span_of context; (Vundef, Vundef); (Vundef, Vundef)].
  forward. forward.
  spans_are_now [(offset_val 0 bound, Vlong (Int64.repr 2)); span_of context;
    (part_pointer root, Vlong (Int64.repr 16)); (Vundef, Vundef)].
  forward. forward.
  spans_are_now [(offset_val 0 bound, Vlong (Int64.repr 2)); span_of context;
    (part_pointer root, Vlong (Int64.repr 16)); span_of message].
  rewrite bound_cut.
  pose proof (Zlength_nonneg (part_bytes context)) as context_nonnegative.
  assert (header_is : upd_Znth 1 (upd_Znth 0 (Zrepeat Vundef 2) (Vint (Int.zero_ext 8 (Int.repr 0))))
      (Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Int64.Z_mod_modulus (Zlength (part_bytes context)))))))
    = map Vubyte (bound_header (Zlength (part_bytes context)))).
  { rewrite Int64.Z_mod_modulus_eq, Z.mod_small, Int.zero_ext_idem, !stored_byte by rep_lia. reflexivity. }
  rewrite header_is.
  assert (header_place : header_of bound = offset_val 0 bound)
    by (unfold header_of; rewrite field_address_offset by auto with field_compatible; reflexivity).
  rewrite <- header_place.
  unfold bound_message_at, bound_parts. cbn [parts_at map]. unfold span_of at 1 2 3 4 5 6.
  cbn [part_pointer part_bytes part_share fst snd]. rewrite root_length.
  entailer!.
Qed.

(* ---- The parts of a digest ---- *)

Lemma parts_at_pointers : forall parts,
  parts_at parts |-- !! Forall (fun part => is_pointer_or_null (part_pointer part)) parts.
Proof.
  induction parts as [| part others induction_hypothesis]; cbn [parts_at].
  - apply prop_right. constructor.
  - sep_apply induction_hypothesis.
    sep_apply (part_at_pointer (part_share part) (part_bytes part) (part_pointer part)).
    Intros. apply prop_right. constructor; [exact H | assumption].
Qed.

(* The spans written, then those that are not. *)
Definition spans_written (first written : list (val * val)) : list (val * val) :=
  first ++ written ++ Zrepeat (Vundef, Vundef) (8 - Zlength first - Zlength written).

Lemma one_more_span : forall first message_spans index, Zlength first <= 4 -> Zlength message_spans = 4 ->
  0 <= index < 4 ->
  Zlength (spans_written first (sublist 0 index message_spans)) = 8 /\
  upd_Znth (Zlength first + index) (spans_written first (sublist 0 index message_spans)) (Znth index message_spans)
  = spans_written first (sublist 0 (index + 1) message_spans).
Proof.
  intros first message_spans index first_length message_length inside. pose proof (Zlength_nonneg first).
  unfold spans_written. split; list_solve.
Qed.

(* The spans of the key, then the one of the position when there is one. *)
Definition first_spans (randomizer public_seed root : message_part) (extra_pointer : val) (extra_length : Z)
    : list (val * val) :=
  map span_of [randomizer; public_seed; root]
  ++ (if extra_length =? 0 then [] else [(extra_pointer, Vlong (Int64.repr extra_length))]).

Lemma first_spans_length : forall randomizer public_seed root extra_pointer extra_length,
  Zlength (first_spans randomizer public_seed root extra_pointer extra_length) = if extra_length =? 0 then 3 else 4.
Proof. intros. unfold first_spans. destruct (extra_length =? 0); reflexivity. Qed.

(* The updates of an array of spans, replaced by the spans they give. *)
Ltac array_is_now array spans :=
  match goal with |- context [data_at _ (tarray t_byte_span _) ?updates array] => change updates with spans end.

(* The span the code reads is that of the part, whatever the type it is given. *)
Ltac span_read message_spans span_is :=
  match goal with |- context [@Znth _ ?default ?index message_spans] => rewrite (span_is default) end; cbv beta iota.

Lemma bound_spans_length : forall bound_share context_length others bound, Zlength others = 3 ->
  Zlength (map span_of (bound_parts bound_share context_length others bound)) = 4.
Proof.
  intros bound_share context_length others bound others_length. rewrite Zlength_map. unfold bound_parts.
  rewrite Zlength_cons. change (Z.succ (Zlength (A := message_part) others) = 4). lia.
Qed.

Lemma body_digest_parts : semax_body Vprog Gprog f_shrincs_digest_parts digest_parts_spec.
Proof.
  start_function. rename H into hash_values, H0 into extra_range, H1 into extra_somewhere.
  unfold digest_key_at. unfold bound_message_at. Intros. rename H into fits, H0 into others_length.
  set (message_parts := bound_parts bound_share context_length others bound) in *.
  assert_PROP (Forall (fun part => is_pointer_or_null (part_pointer part)) [randomizer; public_seed; root]
      /\ Forall (fun part => is_pointer_or_null (part_pointer part)) message_parts) as pointers.
  { sep_apply (parts_at_pointers [randomizer; public_seed; root]). sep_apply (parts_at_pointers message_parts).
    entailer!. }
  destruct pointers as [key_pointers message_pointers].
  inversion_clear key_pointers as [| ? ? randomizer_somewhere rest].
  inversion_clear rest as [| ? ? public_seed_somewhere rest1].
  inversion_clear rest1 as [| ? ? root_somewhere rest2]. clear rest2.
  inversion_clear hash_values as [| ? ? randomizer_length rest].
  inversion_clear rest as [| ? ? public_seed_length rest1].
  inversion_clear rest1 as [| ? ? root_length rest2]. clear rest2.
  change (data_at_ spans_share (tarray t_byte_span 8) spans)
    with (data_at spans_share (tarray t_byte_span 8) (Zrepeat (Vundef, Vundef) 8) spans).
  assert (span_of_a_hash : forall part, hash_value_part part -> span_of part = (part_pointer part, Vlong (Int64.repr 16)))
    by (intros part part_length; unfold span_of; rewrite part_length; reflexivity).
  forward. forward. forward.
  array_is_now spans [(part_pointer randomizer, Vlong (Int64.repr 16)); (Vundef, Vundef); (Vundef, Vundef);
    (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef)].
  forward. forward. forward.
  array_is_now spans [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
    (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef)].
  forward. forward. forward.
  array_is_now spans [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
    (part_pointer root, Vlong (Int64.repr 16)); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef); (Vundef, Vundef);
    (Vundef, Vundef)].
  rewrite <- !span_of_a_hash by assumption.
  forward.
  set (first := first_spans randomizer public_seed root extra_pointer extra_length).
  pose proof (first_spans_length randomizer public_seed root extra_pointer extra_length) as first_length.
  fold first in first_length.
  forward_if (
    PROP ()
    LOCAL (temp _first_count (Vlong (Int64.repr (Zlength first))); temp _parts spans; temp _key key;
           temp _extra extra_pointer; temp _extra_length (Vlong (Int64.repr extra_length)); temp _message bound)
    SEP (data_at spans_share (tarray t_byte_span 8) (spans_written first []) spans;
         data_at key_share t_digest_key (part_pointer randomizer, (part_pointer public_seed, part_pointer root)) key;
         parts_at [randomizer; public_seed; root];
         data_at bound_share (tarray t_byte_span 4) (map span_of message_parts) (spans_of bound);
         spacer bound_share 2 8 bound; parts_at message_parts)).
  - (* The position of the leaf. *)
    rename H into some_extra. rewrite !Int64.unsigned_repr in some_extra by rep_lia.
    assert (not_empty : (extra_length =? 0) = false) by (apply Z.eqb_neq; lia).
    forward. forward. forward.
    array_is_now spans ((map span_of [randomizer; public_seed; root] ++ [(extra_pointer, Vlong (Int64.repr extra_length))])
      ++ [] ++ Zrepeat (Vundef, Vundef) 4).
    unfold spans_written. rewrite first_length, not_empty. unfold first, first_spans. rewrite not_empty.
    entailer!.
  - (* None. *)
    rename H into no_extra. rewrite !Int64.unsigned_repr in no_extra by rep_lia.
    assert (empty : (extra_length =? 0) = true) by (apply Z.eqb_eq; lia).
    forward.
    unfold spans_written. rewrite first_length, empty. unfold first, first_spans. rewrite empty.
    entailer!.
  - assert (few_first : Zlength first <= 4) by (rewrite first_length; destruct (extra_length =? 0); lia).
    pose proof (Zlength_nonneg first) as first_nonnegative.
    assert (message_length : Zlength (map span_of message_parts) = 4)
      by (apply bound_spans_length; exact others_length).
    assert (parts_view : data_at bound_share (tarray t_byte_span 4) (map span_of message_parts) (spans_of bound)
        = field_at bound_share t_bound_message (DOT _parts) (map span_of message_parts) bound)
      by (rewrite field_at_data_at; reflexivity).
    rewrite parts_view.
    assert (span_at : forall index (default : Inhabitant (val * val)), 0 <= index < 4 ->
        @Znth _ default index (map span_of message_parts) = span_of (Znth index message_parts)).
    { intros. rewrite Znth_map by (rewrite Zlength_map in message_length; lia). reflexivity. }
    assert (parts_length : Zlength message_parts = 4) by (rewrite Zlength_map in message_length; exact message_length).
    remember (map span_of message_parts) as message_spans eqn: message_spans_are.
    (* Not an equation: the tactics would undo the name. *)
    apply (fun same => conj same I) in message_spans_are.
    forward_for_simple_bound 4 (EX index : Z,
      PROP ()
      LOCAL (temp _first_count (Vlong (Int64.repr (Zlength first))); temp _parts spans; temp _key key;
             temp _extra extra_pointer; temp _extra_length (Vlong (Int64.repr extra_length)); temp _message bound)
      SEP (data_at spans_share (tarray t_byte_span 8)
             (spans_written first (sublist 0 index message_spans)) spans;
           data_at key_share t_digest_key (part_pointer randomizer, (part_pointer public_seed, part_pointer root)) key;
           parts_at [randomizer; public_seed; root];
           field_at bound_share t_bound_message (DOT _parts) message_spans bound;
           spacer bound_share 2 8 bound; parts_at message_parts))%assert.
    + rewrite sublist_nil. entailer!.
    + rename i into index, H into inside.
      destruct (one_more_span first message_spans index few_first message_length inside)
        as [all_length one_more].
      set (part := Znth index message_parts).
      assert (some_part : is_pointer_or_null (part_pointer part))
        by (rewrite Forall_Znth in message_pointers; apply message_pointers; lia).
      assert (span_is : forall default : Inhabitant (val * val),
        @Znth _ default index message_spans = (part_pointer part, Vlong (Int64.repr (Zlength (part_bytes part)))))
        by (intros; apply span_at; exact inside).
      forward.
      { entailer!. span_read message_spans span_is. exact some_part. }
      span_read message_spans span_is.
      forward.
      forward.
      { entailer!. span_read message_spans span_is. exact I. }
      span_read message_spans span_is.
      forward.
      assert (span_stored : upd_Znth (Zlength first + index) (upd_Znth (Zlength first + index)
          (spans_written first (sublist 0 index message_spans))
          (part_pointer part, snd (Znth (Zlength first + index) (spans_written first (sublist 0 index message_spans)))))
          (fst (Znth (Zlength first + index) (upd_Znth (Zlength first + index)
            (spans_written first (sublist 0 index message_spans))
            (part_pointer part, snd (Znth (Zlength first + index)
              (spans_written first (sublist 0 index message_spans)))))),
           Vlong (Int64.repr (Zlength (part_bytes part))))
        = spans_written first (sublist 0 (index + 1) message_spans)).
      { rewrite upd_Znth_same, upd_Znth_twice by lia. rewrite <- one_more, (span_at index _ inside). reflexivity. }
      match goal with |- context [data_at _ (tarray t_byte_span 8) ?updates spans] =>
        replace updates with (spans_written first (sublist 0 (index + 1) message_spans)) by (symmetry; exact span_stored)
      end.
      entailer!.
    + rewrite sublist_same by lia.
      forward.
      destruct message_spans_are as [message_spans_are _]. rewrite <- parts_view.
      assert (count_is : Int64.repr (Zlength first + 4) = Int64.repr (if extra_length =? 0 then 7 else 8))
        by (rewrite first_length; destruct (extra_length =? 0); reflexivity).
      rewrite count_is.
      assert (all_spans : spans_written first message_spans
        = map span_of [randomizer; public_seed; root]
          ++ (if extra_length =? 0 then [] else [(extra_pointer, Vlong (Int64.repr extra_length))])
          ++ map span_of (bound_parts bound_share context_length others bound)
          ++ (if extra_length =? 0 then [(Vundef, Vundef)] else [])).
      { unfold spans_written. rewrite first_length, message_length, message_spans_are. unfold first, first_spans.
        rewrite <- !app_assoc. destruct (extra_length =? 0); reflexivity. }
      rewrite all_spans, message_spans_are. unfold bound_message_at, digest_key_at.
      entailer!. apply derives_refl.
Qed.

(* ---- H_msg_sf ---- *)

Lemma body_outer_digest : semax_body Vprog Gprog f_shrincs_outer_digest outer_digest_spec.
Proof.
  start_function. rename H into readable_parts, H0 into hash_values, H1 into inner_length, H2 into trailer_length.
  unfold digest_key_at.
  assert_PROP (Forall (fun part => is_pointer_or_null (part_pointer part)) [randomizer; public_seed; root]
      /\ is_pointer_or_null inner_pointer /\ is_pointer_or_null trailer_pointer) as pointers.
  { sep_apply (parts_at_pointers [randomizer; public_seed; root]). unfold bytes_at. entailer!. }
  destruct pointers as (key_pointers & inner_somewhere & trailer_somewhere).
  inversion_clear key_pointers as [| ? ? randomizer_somewhere rest].
  inversion_clear rest as [| ? ? public_seed_somewhere rest1]. clear rest1.
  inversion_clear hash_values as [| ? ? randomizer_length rest].
  inversion_clear rest as [| ? ? public_seed_length rest1]. clear rest1.
  inversion_clear readable_parts as [| ? ? randomizer_readable rest].
  inversion_clear rest as [| ? ? public_seed_readable rest1]. clear rest1.
  unfold hash_value_part in randomizer_length, public_seed_length.
  change (data_at_ Tsh (tarray (Tstruct _shrincs_byte_span noattr) 4) v_parts)
    with (data_at Tsh (tarray t_byte_span 4) (Zrepeat (Vundef, Vundef) 4) v_parts).
  forward. forward. forward.
  array_is_now v_parts [(part_pointer randomizer, Vlong (Int64.repr 16)); (Vundef, Vundef); (Vundef, Vundef);
    (Vundef, Vundef)].
  forward. forward. forward.
  array_is_now v_parts [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
    (Vundef, Vundef); (Vundef, Vundef)].
  forward. forward.
  array_is_now v_parts [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
    (inner_pointer, Vlong (Int64.repr 32)); (Vundef, Vundef)].
  forward. forward.
  array_is_now v_parts [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
    (inner_pointer, Vlong (Int64.repr 32)); (trailer_pointer, Vlong (Int64.repr (Zlength trailer)))].
  set (parts := [randomizer; public_seed; (inner_pointer, inner_share, inner); (trailer_pointer, trailer_share, trailer)]).
  assert (spans_are : [(part_pointer randomizer, Vlong (Int64.repr 16)); (part_pointer public_seed, Vlong (Int64.repr 16));
      (inner_pointer, Vlong (Int64.repr 32)); (trailer_pointer, Vlong (Int64.repr (Zlength trailer)))] = map span_of parts).
  { unfold parts, span_of. cbn [map]. rewrite randomizer_length, public_seed_length. cbn [part_pointer part_bytes fst snd].
    rewrite inner_length. reflexivity. }
  rewrite spans_are.
  assert (parts_joined : concat (map part_bytes parts) = part_bytes randomizer ++ part_bytes public_seed ++ inner ++ trailer)
    by (unfold parts; cbn [map concat]; rewrite app_nil_r; reflexivity).
  assert (parts_split : parts_at parts = (parts_at [randomizer; public_seed] * bytes_at inner_share inner inner_pointer
      * bytes_at trailer_share trailer trailer_pointer)%logic).
  { unfold parts. cbn [parts_at part_share part_bytes part_pointer fst snd]. rewrite !part_with_bytes by lia.
    apply pred_ext; cancel. }
  change (parts_at [randomizer; public_seed; root])
    with (part_at (part_share randomizer) (part_bytes randomizer) (part_pointer randomizer)
      * (part_at (part_share public_seed) (part_bytes public_seed) (part_pointer public_seed) * parts_at [root]))%logic.
  forward_call (engine_pointer, v_parts, digest, engine_share, Tsh, digest_share, parts, gv).
  { rewrite parts_split. cbn [parts_at]. cancel. }
  { repeat split; repeat constructor; try assumption; try (cbn; assumption).
    rewrite parts_joined, !Zlength_app. change (2 ^ 61) with 2305843009213693952. lia. }
  rewrite parts_joined, parts_split. cbn [parts_at]. unfold digest_key_at.
  entailer!.
Qed.

Lemma leaf_position_length : forall height index, Zlength (leaf_position height index) = 9.
Proof. reflexivity. Qed.

Lemma byte_values_of_digest : forall message, byte_values (sha256_bytes message) = sha256 (byte_values message).
Proof.
  intros. unfold sha256_bytes, sha256. generalize (hash_blocks initial_hash (pad (byte_values message))). intros hash.
  unfold digest_bytes. cbn [flat_map]. rewrite !bytes_of_app, !byte_values_app, !byte_values_of_big_endian. reflexivity.
Qed.

(* The eight parts of the inner hash. *)
Definition inner_parts (randomizer public_seed root : message_part) (position : message_part)
    (bound_message : list message_part) : list message_part :=
  [randomizer; public_seed; root; position] ++ bound_message.

Lemma body_stateful_message_digest : semax_body Vprog Gprog f_shrincs_stateful_message_digest
  stateful_message_digest_spec.
Proof.
  start_function. rename H into readable_parts, H0 into hash_values, H1 into message_short.
  pose proof (leaf_position_length height index) as position_length.
  set (position_bytes := leaf_position height index) in *.
  assert_PROP (is_pointer_or_null position) as position_somewhere by (unfold bytes_at; entailer!).
  change (data_at_ Tsh (tarray (Tstruct _shrincs_byte_span noattr) 8) v_parts)
    with (data_at_ Tsh (tarray t_byte_span 8) v_parts).
  forward_call (v_parts, key, position, bound, Tsh, key_share, bound_share, randomizer, public_seed, root, 9, others,
    context_length).
  unfold bound_message_at. Intros. rename H into fits, H0 into others_length.
  set (message_parts := bound_parts bound_share context_length others bound) in *.
  set (parts := inner_parts randomizer public_seed root (position, position_share, position_bytes) message_parts).
  assert (spans_are : map span_of [randomizer; public_seed; root]
      ++ (if 9 =? 0 then [] else [(position, Vlong (Int64.repr 9))]) ++ map span_of message_parts
      ++ (if 9 =? 0 then [(Vundef, Vundef)] else []) = map span_of parts).
  { unfold parts, inner_parts. rewrite map_app, app_nil_r. cbn [map app Z.eqb].
    change (span_of (position, position_share, position_bytes)) with (position, Vlong (Int64.repr (Zlength position_bytes))).
    rewrite position_length. reflexivity. }
  rewrite spans_are.
  assert (parts_count : Zlength parts = 8).
  { pose proof (bound_spans_length bound_share context_length others bound others_length) as four.
    rewrite Zlength_map in four. unfold parts, inner_parts. rewrite Zlength_app.
    change (4 + Zlength message_parts = 8). unfold message_parts. lia. }
  assert (parts_joined : concat (map part_bytes parts)
      = part_bytes randomizer ++ part_bytes public_seed ++ part_bytes root ++ position_bytes
        ++ bound_bytes context_length others).
  { unfold parts, inner_parts. rewrite map_app, concat_app. cbn [map concat]. rewrite app_nil_r, <- !app_assoc.
    reflexivity. }
  assert (parts_split : parts_at parts = (parts_at [randomizer; public_seed; root]
      * bytes_at position_share position_bytes position * parts_at message_parts)%logic).
  { unfold parts, inner_parts.
    change [randomizer; public_seed; root; (position, position_share, position_bytes)]
      with ([randomizer; public_seed; root] ++ [(position, position_share, position_bytes)]).
    rewrite !parts_at_app. unfold parts_at at 2. cbn [part_share part_bytes part_pointer fst snd].
    rewrite part_with_bytes by lia. rewrite sepcon_emp. reflexivity. }
  assert (every_part_readable : Forall (fun part => readable_share (part_share part)) parts).
  { rewrite !Forall_cons_iff in readable_parts. unfold parts, inner_parts, message_parts, bound_parts.
    repeat constructor; try tauto; try assumption. }
  forward_call (engine_pointer, v_parts, v_inner, engine_share, Tsh, Tsh, parts, gv).
  { rewrite parts_count. entailer!. }
  { rewrite parts_count, parts_split. cancel. }
  { rewrite parts_joined, !Zlength_app, position_length.
    inversion_clear hash_values as [| ? ? randomizer_length rest].
    inversion_clear rest as [| ? ? public_seed_length rest1]. inversion_clear rest1 as [| ? ? root_length rest2].
    rewrite randomizer_length, public_seed_length, root_length. lia. }
  rewrite parts_joined, parts_split, parts_count. Intros.
  set (inner := sha256_bytes _).
  assert (key_readable : Forall (fun part => readable_share (part_share part)) [randomizer; public_seed; root])
    by (rewrite !Forall_cons_iff in readable_parts; repeat constructor; tauto).
  forward_call (engine_pointer, key, v_inner, position, digest, engine_share, key_share, Tsh, position_share, digest_share,
    randomizer, public_seed, root, inner, position_bytes, gv).
  assert (digest_is : sha256_bytes (part_bytes randomizer ++ part_bytes public_seed ++ inner ++ position_bytes)
      = stateful_digest_bytes (part_bytes randomizer) (part_bytes public_seed) (part_bytes root) height index
          (bound_bytes context_length others)).
  { unfold stateful_digest_bytes, stateful_message_digest, sha256_bytes at 1.
    assert (position_values : byte_values position_bytes = big_endian 1 height ++ big_endian 8 index)
      by (unfold position_bytes, leaf_position; rewrite bytes_of_app, byte_values_app, !byte_values_of_big_endian;
          reflexivity).
    rewrite !byte_values_app. unfold inner. rewrite byte_values_of_digest, !byte_values_app, position_values.
    reflexivity. }
  rewrite digest_is.
  sep_apply (bytes_to_overwrite Tsh inner 32 v_inner ltac:(apply sha256_length)).
  sep_apply (data_at_data_at_ Tsh (tarray t_byte_span 8) (map span_of parts) v_parts).
  unfold bound_message_at. fold message_parts.
  entailer!.
Qed.
