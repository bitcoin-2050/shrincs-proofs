(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The incremental SHA-256 of the C (src/sha256_stream.h): a stream that has absorbed a message holds the hash
   value of its whole blocks and the bytes after them, and keeps it so whatever the cuts of the message; its
   end gives the SHA-256 of FIPS 180-4. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStream ProgramStandardLibrary HashFacts.
Local Open Scope Z_scope.

(* A comparison of two 64-bit words is one of the numbers they hold. *)
Ltac plain_numbers_in comparison :=
  rewrite ?add64_repr, ?sub64_repr in comparison; repeat rewrite Int64.unsigned_repr in comparison by rep_lia;
  repeat rewrite Int.unsigned_repr in comparison by rep_lia.

Lemma body_copy_state : semax_body Vprog Gprog f_shrincs_copy_state copy_state_spec.
Proof.
  start_function. destruct hash as [a b c d e f g h].
  unfold stored_words. cbn [word_a word_b word_c word_d word_e word_f word_g word_h map].
  do 16 forward.
  entailer!.
Qed.

(* The fields of a stream, one by one: two of them are given to other functions. *)
Definition state_of (stream : val) : val := field_address t_stream (DOT _state) stream.
Definition pending_of (stream : val) : val := field_address t_stream (DOT _pending) stream.

Definition other_fields (stream_share : share) (waiting absorbed secrecy stream : val) : mpred :=
  (field_at stream_share t_stream (DOT _pending_length_bytes) waiting stream
   * field_at stream_share t_stream (DOT _absorbed_length_bytes) absorbed stream
   * field_at stream_share t_stream (DOT _secrecy) secrecy stream * spacer stream_share 116 120 stream)%logic.

Lemma stream_cut : forall stream_share (words pending : list val) (waiting absorbed secrecy stream : val),
  data_at stream_share t_stream (words, (pending, (waiting, (absorbed, secrecy)))) stream
  = (data_at stream_share t_state words (state_of stream)
     * data_at stream_share (tarray tuchar 64) pending (pending_of stream)
     * other_fields stream_share waiting absorbed secrecy stream)%logic.
Proof.
  intros. unfold other_fields, state_of, pending_of.
  unfold_data_at (data_at stream_share t_stream _ stream).
  rewrite (field_at_data_at _ _ (DOT _state)), (field_at_data_at _ _ (DOT _pending)).
  rewrite <- block_is_its_bytes. apply pred_ext; cancel.
Qed.

(* Its fields put together again. *)
Lemma stream_closed : forall stream_share hash (pending : list byte) waiting absorbed secrecy stream,
  data_at stream_share t_state (stored_words hash) (state_of stream)
  * data_at stream_share (tarray tuchar 64) (map Vubyte pending) (pending_of stream)
  * field_at stream_share t_stream (DOT _pending_length_bytes) (Vlong (Int64.repr waiting)) stream
  * field_at stream_share t_stream (DOT _absorbed_length_bytes) (Vlong (Int64.repr absorbed)) stream
  * field_at stream_share t_stream (DOT _secrecy) (Vint secrecy) stream * spacer stream_share 116 120 stream
  |-- data_at stream_share t_stream (stream_contents hash pending waiting absorbed secrecy) stream.
Proof. intros. unfold stream_contents. rewrite stream_cut. unfold other_fields. cancel. Qed.

(* A stream whose fields are those of a message has absorbed it. *)
Lemma stream_has_absorbed : forall stream_share message (pending : list byte) secrecy stream,
  Zlength pending = 64 -> sublist 0 (Zlength message mod 64) pending = after_whole_blocks message ->
  data_at stream_share t_stream (stream_contents (hash_blocks initial_hash (byte_values message)) pending
    (Zlength message mod 64) (Zlength message) secrecy) stream
  |-- absorbed_at stream_share message stream.
Proof. intros. unfold absorbed_at. Exists pending secrecy. entailer!. Qed.

(* The place of a field is an offset from the stream. *)
Ltac place_of_a_field :=
  entailer!; unfold state_of, pending_of; rewrite ?field_address_offset by auto with field_compatible;
  simpl; rewrite ?offset_offset_val; reflexivity.

Lemma body_stream_resume : semax_body Vprog Gprog f_shrincs_stream_resume stream_resume_spec.
Proof.
  start_function.
  change (data_at_ stream_share t_stream stream) with (data_at stream_share t_stream
    (Zrepeat Vundef 8, (Zrepeat Vundef 64, (Vundef, (Vundef, Vundef)))) stream).
  assert_PROP (field_compatible t_stream [] stream) as fits by entailer!.
  rewrite stream_cut. Intros.
  forward_call (state_of stream, state_pointer, stream_share, state_share, hash).
  { place_of_a_field. }
  forward_call (pending_of stream, stream_share, Byte.zero, 64).
  { place_of_a_field. }
  rewrite (bytes_of_length stream_share (Zrepeat Byte.zero 64) 64) by reflexivity.
  unfold other_fields. Intros.
  forward. forward. forward.
  unfold absorbed_at, stream_contents.
  Exists (Zrepeat Byte.zero 64) Int.zero.
  rewrite stream_cut. unfold other_fields, after_whole_blocks.
  rewrite H, Z.sub_0_r, !sublist_nil. rewrite <- H0.
  entailer!.
Qed.

Lemma hash_of_nothing : hash_blocks initial_hash (byte_values []) = initial_hash.
Proof. reflexivity. Qed.

Lemma body_stream_init : semax_body Vprog Gprog f_shrincs_stream_init stream_init_spec.
Proof.
  start_function. unfold initial_state_in_memory.
  forward_call (stream, gv _SHRINCS_INITIAL_STATE, stream_share, Ers, initial_hash, @nil byte).
  unfold initial_state_in_memory. entailer!.
Qed.

(* ---- The pending block ---- *)

Lemma body_stream_fill_pending : semax_body Vprog Gprog f_shrincs_stream_fill_pending stream_fill_pending_spec.
Proof.
  start_function.
  assert_PROP (Zlength data <= Int64.max_unsigned) as data_bound
    by (sep_apply (bytes_at_bound data_share data data_pointer); entailer!).
  pose proof (Zlength_nonneg data) as data_nonnegative.
  assert_PROP (field_compatible t_stream [] stream) as fits by entailer!.
  unfold stream_contents. rewrite stream_cut. unfold other_fields. Intros.
  forward. forward.
  forward_if (temp _t'1 (Vlong (Int64.repr (Z.min (Zlength data) (64 - waiting))))).
  { plain_numbers_in H1. forward. entailer!. do 2 f_equal. lia. }
  { plain_numbers_in H1. forward. entailer!. do 2 f_equal. lia. }
  forward.
  set (copied := Z.min (Zlength data) (64 - waiting)).
  assert (copied_range : 0 <= copied <= 64 - waiting) by (subst copied; lia).
  assert (copied_inside : copied <= Zlength data) by (subst copied; lia).
  forward_if (PROP ()
    LOCAL (temp _copied (Vlong (Int64.repr copied)); temp _stream stream)
    SEP (data_at stream_share t_state (stored_words hash) (state_of stream);
         data_at stream_share (tarray tuchar 64)
           (map Vubyte (sublist 0 waiting pending ++ sublist 0 copied data ++ sublist (waiting + copied) 64 pending))
           (pending_of stream);
         other_fields stream_share (Vlong (Int64.repr waiting)) (Vlong (Int64.repr absorbed)) (Vint secrecy) stream;
         bytes_at data_share data data_pointer)).
  - forward.
    plain_numbers_in H1.
    assert (over_length : Zlength (sublist waiting (waiting + copied) pending) = copied) by list_solve.
    assert (copied_length : Zlength (sublist 0 copied data) = copied) by list_solve.
    rewrite <- (bytes_of_length stream_share pending 64) by assumption.
    rewrite (bytes_cut_in_three stream_share pending waiting (waiting + copied)) by lia.
    rewrite (bytes_cut_in_two data_share data copied) by lia.
    Intros.
    sep_apply (bytes_to_overwrite stream_share (sublist waiting (waiting + copied) pending) copied
      (offset_val waiting (pending_of stream)) over_length).
    forward_call (offset_val waiting (pending_of stream), data_pointer, stream_share, data_share, sublist 0 copied data).
    { rewrite copied_length. place_of_a_field. }
    { rewrite copied_length. cancel. }
    assert (new_length : Zlength (sublist 0 waiting pending ++ sublist 0 copied data
      ++ sublist (waiting + copied) 64 pending) = 64) by list_solve.
    rewrite <- (bytes_of_length stream_share _ 64) by exact new_length.
    assert (before_length : Zlength (sublist 0 waiting pending) = waiting) by list_solve.
    rewrite !bytes_at_app, before_length, copied_length, offset_offset_val, H, (bytes_cut_in_two data_share data copied)
      by lia.
    unfold other_fields. entailer!.
  - forward.
    plain_numbers_in H1. assert (nothing : copied = 0) by lia. 
    assert (unchanged : sublist 0 waiting pending ++ sublist 0 copied data ++ sublist (waiting + copied) 64 pending
      = pending) by (rewrite nothing; list_solve).
    rewrite unchanged.
    unfold other_fields. entailer!.
  - unfold other_fields. Intros. forward. forward. forward.
    Exists copied. unfold stream_contents. rewrite stream_cut. unfold other_fields. entailer!.
Qed.

(* ---- More bytes ---- *)

(* A part that is not empty is bytes like others. *)
Lemma part_with_bytes : forall data_share data data_pointer, Zlength data <> 0 ->
  part_at data_share data data_pointer = bytes_at data_share data data_pointer.
Proof. intros data_share data data_pointer not_empty. destruct data; [contradiction | reflexivity]. Qed.

(* A message is its whole blocks, then the bytes after them. *)
Lemma whole_blocks_then_rest : forall message,
  let whole := sublist 0 (Zlength message - Zlength message mod 64) message in
  message = whole ++ after_whole_blocks message /\ Zlength whole mod 64 = 0 /\
  Zlength (after_whole_blocks message) = Zlength message mod 64.
Proof.
  intros message whole. pose proof (Zlength_nonneg message). pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)).
  pose proof (Z.mod_le (Zlength message) 64 ltac:(lia) ltac:(lia)).
  assert (whole_length : Zlength whole = Zlength message - Zlength message mod 64) by (subst whole; list_solve).
  split3.
  - subst whole. unfold after_whole_blocks. rewrite <- sublist_split, sublist_same by lia. reflexivity.
  - rewrite whole_length, Zminus_mod_idemp_r, Z.sub_diag. reflexivity.
  - unfold after_whole_blocks. list_solve.
Qed.

(* The state of a stream that has absorbed `message`, then the block that completes the pending one. *)
Lemma hash_of_completed_block : forall message more, (Zlength message + Zlength more) mod 64 = 0 ->
  Zlength message mod 64 + Zlength more = 64 ->
  hash_blocks (hash_blocks initial_hash (byte_values message)) (byte_values (after_whole_blocks message ++ more))
  = hash_blocks initial_hash (byte_values (message ++ more)).
Proof.
  intros message more aligned one_block.
  destruct (whole_blocks_then_rest message) as (cut & whole_aligned & rest_length).
  set (whole := sublist 0 (Zlength message - Zlength message mod 64) message) in *.
  set (rest := after_whole_blocks message) in *.
  pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)).
  rewrite cut at 1. rewrite (hash_blocks_whole_part _ whole rest) by lia.
  rewrite cut at 1. rewrite <- app_assoc, (hash_blocks_app _ whole) by exact whole_aligned. reflexivity.
Qed.

(* Too few bytes to complete a block change no hash value. *)
Lemma hash_while_waiting : forall message more, Zlength message mod 64 + Zlength more < 64 ->
  hash_blocks initial_hash (byte_values (message ++ more)) = hash_blocks initial_hash (byte_values message).
Proof.
  intros message more short.
  destruct (whole_blocks_then_rest message) as (cut & whole_aligned & rest_length).
  set (whole := sublist 0 (Zlength message - Zlength message mod 64) message) in *.
  set (rest := after_whole_blocks message) in *.
  pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)). pose proof (Zlength_nonneg more).
  rewrite cut. rewrite <- app_assoc, !(hash_blocks_whole_part _ whole) by (rewrite ?Zlength_app; lia). reflexivity.
Qed.

(* As many bytes wait as before, and those given. *)
Lemma rest_while_waiting : forall message more, Zlength message mod 64 + Zlength more < 64 ->
  Zlength (message ++ more) mod 64 = Zlength message mod 64 + Zlength more /\
  after_whole_blocks (message ++ more) = after_whole_blocks message ++ more.
Proof.
  intros message more short.
  pose proof (Zlength_nonneg message). pose proof (Zlength_nonneg more).
  pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)).
  pose proof (Z.mod_le (Zlength message) 64 ltac:(lia) ltac:(lia)).
  assert (waiting : Zlength (message ++ more) mod 64 = Zlength message mod 64 + Zlength more).
  { rewrite Zlength_app, <- Zplus_mod_idemp_l. apply Z.mod_small. lia. }
  split; [exact waiting |].
  unfold after_whole_blocks. rewrite waiting, Zlength_app.
  replace (Zlength message + Zlength more - (Zlength message mod 64 + Zlength more))
    with (Zlength message - Zlength message mod 64) by lia.
  list_solve.
Qed.

(* The hash value after the whole blocks of a longer message, and what is left of it. *)
Lemma hash_of_more_blocks : forall message data first last, 0 <= first <= last -> last <= Zlength data ->
  (Zlength message + first) mod 64 = 0 ->
  hash_blocks (hash_blocks initial_hash (byte_values (message ++ sublist 0 first data))) (byte_values (sublist first last data))
  = hash_blocks initial_hash (byte_values (message ++ sublist 0 last data)).
Proof.
  intros message data first last ordered inside aligned.
  rewrite <- hash_blocks_app by (rewrite Zlength_app, Zlength_sublist, Z.sub_0_r by lia; exact aligned).
  rewrite <- app_assoc, <- sublist_split by lia. reflexivity.
Qed.

Lemma absorbed_to_the_end : forall message data last, 0 <= last <= Zlength data -> Zlength data - last < 64 ->
  (Zlength message + last) mod 64 = 0 ->
  hash_blocks initial_hash (byte_values (message ++ sublist 0 last data))
    = hash_blocks initial_hash (byte_values (message ++ data)) /\
  Zlength (message ++ data) mod 64 = Zlength data - last /\
  after_whole_blocks (message ++ data) = sublist last (Zlength data) data.
Proof.
  intros message data last inside short aligned. pose proof (Zlength_nonneg message).
  assert (waiting : Zlength (message ++ data) mod 64 = Zlength data - last).
  { rewrite Zlength_app. replace (Zlength message + Zlength data) with (Zlength message + last + (Zlength data - last)) by lia.
    rewrite <- Zplus_mod_idemp_l, aligned. apply Z.mod_small. lia. }
  split3; [| exact waiting |].
  - pose proof (hash_of_more_blocks message data last (Zlength data) ltac:(lia) ltac:(lia) aligned) as more.
    rewrite (sublist_same 0 (Zlength data) data) in more by reflexivity.
    rewrite (hash_blocks_short _ (sublist last (Zlength data) data)) in more by (rewrite Zlength_sublist; lia).
    exact more.
  - unfold after_whole_blocks. rewrite waiting, Zlength_app. list_solve.
Qed.

Lemma first_two_of_three : forall (first second third : list byte),
  sublist 0 (Zlength first + Zlength second) (first ++ sublist 0 (Zlength second) second ++ third) = first ++ second.
Proof. intros. list_solve. Qed.

Lemma body_stream_update : semax_body Vprog Gprog f_shrincs_stream_update stream_update_spec.
Proof.
  start_function.
  assert_PROP (Zlength data <= Int64.max_unsigned) as data_bound.
  { destruct data as [| first others]; [entailer!; rewrite Zlength_nil; rep_lia |]. unfold part_at.
    sep_apply (bytes_at_bound data_share (first :: others) data_pointer). entailer!. }
  pose proof (Zlength_nonneg data) as data_nonnegative.
  forward_if.
  { (* No byte. *)
    apply (f_equal Int64.unsigned) in H. rewrite Int64.unsigned_zero, Int64.unsigned_repr in H by rep_lia.
    apply Zlength_nil_inv in H. subst data. forward. rewrite app_nil_r. entailer!. }
  assert (some_byte : Zlength data <> 0) by (intro empty; apply H; rewrite empty; reflexivity).
  rewrite part_with_bytes by exact some_byte. clear H.
  assert_PROP (isptr data_pointer) as some_address by (unfold bytes_at; entailer!).
  unfold absorbed_at at 1. Intros pending secrecy.
  rename H into pending_length, H0 into waiting_bytes.
  assert_PROP (field_compatible t_stream [] stream) as fits by entailer!.
  unfold stream_contents. rewrite stream_cut. unfold other_fields. Intros.
  forward. forward. forward. forward.
  rewrite add64_repr.
  pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)) as waiting_range.
  pose proof (Zlength_nonneg message) as message_nonnegative.
  forward_if (EX position : Z, EX pending_now : list byte,
    PROP (0 <= position <= Zlength data; (Zlength message + position) mod 64 = 0; Zlength pending_now = 64)
    LOCAL (temp _position (Vlong (Int64.repr position)); gvars gv; temp _stream stream; temp _hashing engine_pointer;
           temp _data data_pointer; temp _length (Vlong (Int64.repr (Zlength data))))
    SEP (data_at stream_share t_state
           (stored_words (hash_blocks initial_hash (byte_values (message ++ sublist 0 position data)))) (state_of stream);
         data_at stream_share (tarray tuchar 64) (map Vubyte pending_now) (pending_of stream);
         field_at stream_share t_stream (DOT _pending_length_bytes) (Vlong (Int64.repr 0)) stream;
         field_at stream_share t_stream (DOT _absorbed_length_bytes)
           (Vlong (Int64.repr (Zlength message + Zlength data))) stream;
         field_at stream_share t_stream (DOT _secrecy) (Vint secrecy) stream; spacer stream_share 116 120 stream;
         engine_at engine_share engine_pointer; bytes_at data_share data data_pointer; constants_in_memory gv))%assert.
  - (* Bytes were waiting: those given come after them. *)
    plain_numbers_in H.
    sep_apply (stream_closed stream_share (hash_blocks initial_hash (byte_values message)) pending
      (Zlength message mod 64) (Zlength message + Zlength data) secrecy stream).
    forward_call (stream, data_pointer, stream_share, data_share, hash_blocks initial_hash (byte_values message), pending,
      Zlength message mod 64, Zlength message + Zlength data, secrecy, data).
    Intros copied. rename H0 into copied_is.
    unfold stream_contents. rewrite stream_cut. unfold other_fields. Intros.
    forward.
    assert (new_length : Zlength (sublist 0 (Zlength message mod 64) pending ++ sublist 0 copied data
      ++ sublist (Zlength message mod 64 + copied) 64 pending) = 64) by list_solve.
    rewrite waiting_bytes in *.
    assert (rest_length : Zlength (after_whole_blocks message) = Zlength message mod 64)
      by (rewrite <- waiting_bytes; list_solve).
    assert (copied_length : Zlength (sublist 0 copied data) = copied) by list_solve.
    forward_if (PROP ((Zlength message mod 64 + copied = 64)%Z)
      LOCAL (temp _position (Vlong (Int64.repr copied)); gvars gv; temp _stream stream; temp _hashing engine_pointer;
             temp _data data_pointer; temp _length (Vlong (Int64.repr (Zlength data))))
      SEP (data_at stream_share t_state (stored_words (hash_blocks initial_hash (byte_values message))) (state_of stream);
           bytes_at stream_share (after_whole_blocks message ++ sublist 0 copied data) (pending_of stream);
           field_at stream_share t_stream (DOT _pending_length_bytes) (Vlong (Int64.repr 64)) stream;
           field_at stream_share t_stream (DOT _absorbed_length_bytes)
             (Vlong (Int64.repr (Zlength message + Zlength data))) stream;
           field_at stream_share t_stream (DOT _secrecy) (Vint secrecy) stream; spacer stream_share 116 120 stream;
           engine_at engine_share engine_pointer; bytes_at data_share data data_pointer; constants_in_memory gv)).
    { (* The block is not full: all of them wait. *)
      plain_numbers_in H0.
      assert (all_copied : copied = Zlength data) by lia. clear copied_is. subst copied.
      destruct (rest_while_waiting message data ltac:(lia)) as [waiting_now rest_now].
      forward. unfold absorbed_at.
      Exists (after_whole_blocks message ++ sublist 0 (Zlength data) data
        ++ sublist (Zlength message mod 64 + Zlength data) 64 pending) secrecy.
      rewrite part_with_bytes by exact some_byte.
      rewrite waiting_now, rest_now, hash_while_waiting by lia.
      unfold stream_contents. rewrite stream_cut. unfold other_fields. rewrite (Zlength_app _ message data).
      entailer!.
      rewrite <- rest_length. apply first_two_of_three. }
    { (* The block is full. *)
      plain_numbers_in H0. forward.
      assert (full : Zlength message mod 64 + copied = 64) by lia.
      clear copied_is. rewrite full in *. rewrite (sublist_nil_gen pending 64 64), app_nil_r in * by lia.
      rewrite (bytes_of_length stream_share _ 64) by exact new_length.
      entailer!. }
    Intros. rename H0 into full.
    forward.
    assert (block_length : Zlength (after_whole_blocks message ++ sublist 0 copied data) = 64 * 1)
      by (rewrite Zlength_app; lia).
    forward_call (engine_pointer, state_of stream, pending_of stream, engine_share, stream_share, stream_share,
      hash_blocks initial_hash (byte_values message), after_whole_blocks message ++ sublist 0 copied data, 1, secrecy, gv).
    { place_of_a_field. }
    assert (aligned : (Zlength message + copied) mod 64 = 0).
    { rewrite <- Zplus_mod_idemp_l, full. reflexivity. }
    rewrite hash_of_completed_block by (rewrite copied_length; assumption).
    forward.
    Exists copied (after_whole_blocks message ++ sublist 0 copied data).
    rewrite (bytes_of_length stream_share _ 64) by exact block_length.
    entailer!.
  - (* No byte was waiting. *)
    plain_numbers_in H. forward.
    assert (none_waiting : Zlength message mod 64 = 0) by lia.
    Exists 0 pending. rewrite sublist_nil, app_nil_r, Z.add_0_r, none_waiting.
    entailer!.
  - Intros position pending_now. rename H into position_range, H0 into aligned, H1 into pending_now_length.
    assert (hash_now_aligned : Zlength (message ++ sublist 0 position data) mod 64 = 0)
      by (rewrite Zlength_app, Zlength_sublist, Z.sub_0_r by lia; exact aligned).
    set (count := (Zlength data - position) / 64).
    assert (count_range : 0 <= count /\ 64 * count <= Zlength data - position < 64 * count + 64).
    { subst count. pose proof (Z.div_mod (Zlength data - position) 64 ltac:(lia)).
      pose proof (Z.mod_pos_bound (Zlength data - position) 64 ltac:(lia)).
      pose proof (Z.div_pos (Zlength data - position) 64 ltac:(lia) ltac:(lia)). lia. }
    forward.
    assert (count_word : Int64.divu (Int64.sub (Int64.repr (Zlength data)) (Int64.repr position))
      (Int64.repr (Int.unsigned (Int.repr 64))) = Int64.repr count).
    { unfold Int64.divu. rewrite sub64_repr, Int.unsigned_repr, !Int64.unsigned_repr by rep_lia. reflexivity. }
    rewrite count_word.
    set (last := position + 64 * count).
    assert (last_aligned : (Zlength message + last) mod 64 = 0).
    { subst last. replace (Zlength message + (position + 64 * count)) with (Zlength message + position + count * 64) by lia.
      rewrite Z.mod_add by lia. exact aligned. }
    forward_if (PROP ()
      LOCAL (temp _position (Vlong (Int64.repr last)); gvars gv; temp _stream stream; temp _hashing engine_pointer;
             temp _data data_pointer; temp _length (Vlong (Int64.repr (Zlength data))))
      SEP (data_at stream_share t_state
             (stored_words (hash_blocks initial_hash (byte_values (message ++ sublist 0 last data)))) (state_of stream);
           data_at stream_share (tarray tuchar 64) (map Vubyte pending_now) (pending_of stream);
           field_at stream_share t_stream (DOT _pending_length_bytes) (Vlong (Int64.repr 0)) stream;
           field_at stream_share t_stream (DOT _absorbed_length_bytes)
             (Vlong (Int64.repr (Zlength message + Zlength data))) stream;
           field_at stream_share t_stream (DOT _secrecy) (Vint secrecy) stream; spacer stream_share 116 120 stream;
           engine_at engine_share engine_pointer; bytes_at data_share data data_pointer; constants_in_memory gv)).
    + (* Whole blocks go to the engine where they are. *)
      forward.
      assert (blocks_length : Zlength (sublist position last data) = 64 * count) by list_solve.
      rewrite (bytes_cut_in_three data_share data position last) by lia. Intros.
      forward_call (engine_pointer, state_of stream, offset_val position data_pointer, engine_share, stream_share,
        data_share, hash_blocks initial_hash (byte_values (message ++ sublist 0 position data)),
        sublist position last data, count, secrecy, gv).
      { place_of_a_field. }
      rewrite hash_of_more_blocks by lia.
      forward.
      rewrite (bytes_cut_in_three data_share data position last) by lia.
      entailer!. do 2 f_equal. lia.
    + (* No whole block is left. *)
      plain_numbers_in H. forward. assert (same_place : last = position) by lia. rewrite same_place. entailer!.
    + (* What is left waits. *)
      destruct (absorbed_to_the_end message data last ltac:(lia) ltac:(lia) last_aligned)
        as (hash_at_the_end & waiting_now & rest_now).
      rewrite hash_at_the_end.
      forward_if.
      * plain_numbers_in H.
        assert (rest_length : Zlength (sublist last (Zlength data) data) = Zlength data - last)
          by (rewrite Zlength_sublist; lia).
        sep_apply (stream_closed stream_share (hash_blocks initial_hash (byte_values (message ++ data))) pending_now 0
          (Zlength message + Zlength data) secrecy stream).
        rewrite (bytes_cut_in_two data_share data last) by lia. Intros.
        forward_call (stream, offset_val last data_pointer, stream_share, data_share,
          hash_blocks initial_hash (byte_values (message ++ data)), pending_now, 0, Zlength message + Zlength data, secrecy,
          sublist last (Zlength data) data).
        { rewrite rest_length. entailer!. }
        Intros copied. rename H0 into copied_is.
        rewrite rest_length in copied_is. assert (all_copied : copied = Zlength data - last) by lia.
        rewrite all_copied. rewrite Z.add_0_l, sublist_nil, app_nil_l.
        rewrite (sublist_same 0 (Zlength data - last)) by lia.
        assert (pending_length_now : Zlength (sublist last (Zlength data) data
          ++ sublist (Zlength data - last) 64 pending_now) = 64)
          by (rewrite Zlength_app, rest_length, Zlength_sublist by lia; lia).
        rewrite <- waiting_now at 2. rewrite <- (Zlength_app _ message data).
        sep_apply (stream_has_absorbed stream_share (message ++ data) (sublist last (Zlength data) data
          ++ sublist (Zlength data - last) 64 pending_now) secrecy stream pending_length_now).
        { rewrite waiting_now, rest_now. rewrite <- rest_length at 1.
          rewrite sublist0_app1, sublist_same by (try rewrite rest_length; lia). reflexivity. }
        rewrite part_with_bytes, (bytes_cut_in_two data_share data last data_pointer) by (exact some_byte || lia).
        entailer!.
      * plain_numbers_in H. forward.
        assert (at_the_end : last = Zlength data) by lia.
        rewrite part_with_bytes by exact some_byte.
        sep_apply (stream_closed stream_share (hash_blocks initial_hash (byte_values (message ++ data))) pending_now 0
          (Zlength message + Zlength data) secrecy stream).
        replace 0 with (Zlength (message ++ data) mod 64) by lia. rewrite <- (Zlength_app _ message data).
        sep_apply (stream_has_absorbed stream_share (message ++ data) pending_now secrecy stream pending_now_length).
        { rewrite waiting_now, rest_now, at_the_end, Z.sub_diag, !sublist_nil. reflexivity. }
        entailer!.
Qed.
