(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hashes of one key (src/tweakable.h): the state after pk_seed and its zeros, the blocks of F, H and H_grind,
   and what they give, which is what BIP 363 writes. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ParameterSizes HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses VerifBlocks.
Local Open Scope Z_scope.

(* ---- The last block of a message of two blocks ---- *)

Lemma padded_tail_length : forall tail, Zlength tail <= 55 -> Zlength (padded_tail tail) = 64.
Proof.
  intros tail short. pose proof (Zlength_nonneg tail). unfold padded_tail.
  rewrite !Zlength_app, Zlength_Zrepeat, big_endian_length by lia. rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma hash_of_one_block : forall hash block, whole_block block ->
  hash_blocks hash (byte_values block) = compress hash (block_words (byte_values block)).
Proof.
  intros hash block whole. unfold whole_block in whole. rewrite Zlength_correct in whole.
  unfold hash_blocks, byte_values. rewrite length_map. replace (length block) with 64%nat by lia.
  change (64 / 64)%nat with 1%nat. cbn [pieces fold_left].
  rewrite firstn_all2 by (rewrite length_map; lia). reflexivity.
Qed.

Lemma sha256_of_two_blocks : forall first tail, Zlength first = 64 -> Zlength tail <= 55 ->
  sha256 (byte_values (first ++ tail))
  = digest_bytes (compress (hash_blocks initial_hash (byte_values first)) (block_words (byte_values (padded_tail tail)))).
Proof.
  intros first tail whole short. pose proof (Zlength_nonneg tail).
  destruct (padded_message (first ++ tail)) as [padded _].
  assert (padding_is : (first ++ tail) ++ padding_of (first ++ tail) = first ++ padded_tail tail).
  { rewrite <- app_assoc. f_equal. unfold padded_tail, padding_of. f_equal.
    assert (zeros_are : zero_count (first ++ tail) = 55 - Zlength tail).
    { unfold zero_count. rewrite Zlength_app, whole. replace (64 + Zlength tail) with (Zlength tail + 1 * 64) by lia.
      rewrite Z_mod_plus_full, (Z.mod_small (Zlength tail)) by lia.
      replace (119 - Zlength tail) with (55 - Zlength tail + 1 * 64) by lia.
      rewrite Z_mod_plus_full, Z.mod_small by lia. reflexivity. }
    rewrite zeros_are, Zlength_app, whole. reflexivity. }
  unfold sha256. rewrite <- padded, padding_is.
  rewrite hash_blocks_app by (rewrite whole; reflexivity).
  rewrite hash_of_one_block by (apply padded_tail_length; exact short). reflexivity.
Qed.

(* A block hashed from the state of the key is a hash of the BIP. *)
Lemma block_hash_from_seed : forall pk_seed tail, Zlength pk_seed = 16 -> Zlength tail <= 55 ->
  block_hash (seeded_state pk_seed) (padded_tail tail)
  = bytes_of (firstn 16 (sha256 (byte_values pk_seed ++ zeros 48 ++ byte_values tail))).
Proof.
  intros pk_seed tail seed_length short. unfold block_hash, seeded_state.
  rewrite <- sha256_of_two_blocks; [| rewrite Zlength_app, seed_length; reflexivity | exact short].
  rewrite <- app_assoc, !byte_values_app. reflexivity.
Qed.

Lemma tweakable_hash_of_a_block : forall pk_seed address input, Zlength pk_seed = 16 -> Zlength address = 22 ->
  Zlength input <= 33 ->
  block_hash (seeded_state pk_seed) (padded_tail (address ++ input)) = tweakable_hash_bytes pk_seed address input.
Proof.
  intros pk_seed address input seed_length address_length short.
  rewrite block_hash_from_seed by (rewrite ?Zlength_app; lia). rewrite byte_values_app. reflexivity.
Qed.

Lemma grind_tail_length : forall address digest counter, Zlength address = 22 -> Zlength digest = 32 ->
  Zlength (grind_tail address digest counter) = 52.
Proof.
  intros address digest counter address_length digest_length. unfold grind_tail.
  rewrite !Zlength_app, Zlength_sublist, digest_length, big_endian_length by lia. reflexivity.
Qed.

Lemma grind_hash_of_a_block : forall pk_seed address digest counter, Zlength pk_seed = 16 -> Zlength address = 22 ->
  Zlength digest = 32 ->
  block_hash (seeded_state pk_seed) (padded_tail (grind_tail address digest counter))
  = grind_hash_bytes pk_seed address digest counter.
Proof.
  intros pk_seed address digest counter seed_length address_length digest_length.
  rewrite block_hash_from_seed by (rewrite ?grind_tail_length; (assumption || lia)). unfold grind_tail.
  unfold grind_hash_bytes, grind_hash. rewrite !byte_values_app, byte_values_of_big_endian.
  do 6 f_equal. unfold sublist, byte_values. rewrite firstn_map. reflexivity.
Qed.

(* ---- One piece of some bytes, written over ---- *)

Definition with_piece (place : Z) (piece bytes : list byte) : list byte :=
  sublist 0 place bytes ++ piece ++ sublist (place + Zlength piece) (Zlength bytes) bytes.

Lemma piece_aside : forall memory_share bytes place piece pointer,
  0 <= place -> place + Zlength piece <= Zlength bytes ->
  bytes_at memory_share bytes pointer
  |-- data_at_ memory_share (tarray tuchar (Zlength piece)) (offset_val place pointer)
      * (bytes_at memory_share piece (offset_val place pointer)
         -* bytes_at memory_share (with_piece place piece bytes) pointer).
Proof.
  intros memory_share bytes place piece pointer place_nonnegative inside.
  pose proof (Zlength_nonneg piece) as piece_nonnegative.
  rewrite (bytes_cut_in_three memory_share bytes place (place + Zlength piece)) by lia.
  sep_apply (bytes_to_overwrite memory_share (sublist place (place + Zlength piece) bytes) (Zlength piece)
    (offset_val place pointer) ltac:(rewrite Zlength_sublist; lia)).
  cancel. apply -> wand_sepcon_adjoint.
  unfold with_piece. rewrite !bytes_at_app, offset_offset_val, Zlength_sublist, Z.sub_0_r by lia. cancel.
Qed.

Lemma piece_written : forall memory_share bytes place piece pointer,
  bytes_at memory_share piece (offset_val place pointer)
  * (bytes_at memory_share piece (offset_val place pointer)
     -* bytes_at memory_share (with_piece place piece bytes) pointer)
  |-- bytes_at memory_share (with_piece place piece bytes) pointer.
Proof. intros. apply modus_ponens_wand. Qed.

(* A piece of the tail of a block takes the place of another of the same length. *)
Lemma piece_of_a_tail : forall before old after piece, Zlength piece = Zlength old ->
  with_piece (Zlength before) piece (padded_tail (before ++ old ++ after)) = padded_tail (before ++ piece ++ after).
Proof.
  intros before old after piece same_length. unfold with_piece, padded_tail.
  assert (tails_same : Zlength (before ++ piece ++ after) = Zlength (before ++ old ++ after))
    by (rewrite !Zlength_app; lia).
  rewrite tails_same. set (padding := [Byte.repr 128] ++ _).
  rewrite <- !app_assoc. pose proof (Zlength_nonneg before). pose proof (Zlength_nonneg old).
  rewrite sublist_app1, sublist_same by lia. do 2 f_equal.
  rewrite app_assoc, Zlength_app. rewrite sublist_app2 by (rewrite Zlength_app; lia).
  rewrite sublist_same; [reflexivity | rewrite Zlength_app; lia | lia].
Qed.

(* ---- The blocks ---- *)

(* The bytes of a structure t_block, seen as bytes. *)
Lemma block_bytes : forall block_share block pointer, Zlength block = 64 ->
  data_at block_share t_block (map Vubyte block) pointer = bytes_at block_share block pointer.
Proof. intros. rewrite block_is_its_bytes. symmetry. apply bytes_of_length. assumption. Qed.

Lemma template_bytes : forall tail_length, 0 <= tail_length <= 55 ->
  let started := Zrepeat Byte.zero tail_length ++ [Byte.repr 128] ++ Zrepeat Byte.zero (63 - tail_length) in
  Zlength started = 64 /\
  upd_Znth tail_length (map Vubyte (Zrepeat Byte.zero 64)) (Vubyte (Byte.repr 128)) = map Vubyte started /\
  with_piece 56 (bytes_of (big_endian 8 (8 * (64 + tail_length)))) started
  = padded_tail (Zrepeat Byte.zero tail_length).
Proof.
  intros tail_length range started.
  assert (started_length : Zlength started = 64)
    by (unfold started; rewrite !Zlength_app, !Zlength_Zrepeat, Zlength_cons, Zlength_nil by lia; lia).
  assert (front : sublist 0 56 started
    = Zrepeat Byte.zero tail_length ++ [Byte.repr 128] ++ Zrepeat Byte.zero (55 - tail_length))
    by (unfold started; list_solve).
  split; [exact started_length | split].
  - unfold started. list_solve.
  - unfold with_piece, padded_tail. rewrite front, started_length, big_endian_length, Zlength_Zrepeat by lia.
    change (56 + 8) with 64. rewrite sublist_nil, app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma body_one_block_template : semax_body Vprog Gprog f_shrincs_one_block_template one_block_template_spec.
Proof.
  start_function. rename H into tail_range.
  destruct (template_bytes tail_length tail_range) as (started_length & started_is & template_is).
  set (started := Zrepeat Byte.zero tail_length ++ [Byte.repr 128] ++ Zrepeat Byte.zero (63 - tail_length)) in *.
  assert_PROP (isptr block_pointer) as block_somewhere by entailer!.
  forward_call (block_pointer, block_share, Byte.zero, 64).
  rewrite <- (block_bytes block_share (Zrepeat Byte.zero 64)) by reflexivity.
  forward.
  change (Vint (Int.zero_ext 8 (Int.repr 128))) with (Vubyte (Byte.repr 128)). rewrite started_is.
  rewrite block_bytes by exact started_length.
  forward.
  assert (bits_word : Int64.mul (Int64.add (Int64.repr (Int.unsigned (Int.repr 64))) (Int64.repr tail_length))
      (Int64.repr (Int.unsigned (Int.repr 8))) = Int64.repr (8 * (64 + tail_length))).
  { change (Int.unsigned (Int.repr 64)) with 64. change (Int.unsigned (Int.repr 8)) with 8.
    rewrite add64_repr, mul64_repr. f_equal. lia. }
  rewrite bits_word.
  set (bit_length := bytes_of (big_endian 8 (8 * (64 + tail_length)))) in *.
  assert (bit_length_length : Zlength bit_length = 8) by (apply (big_endian_length 8)).
  sep_apply (piece_aside block_share started 56 bit_length block_pointer ltac:(lia) ltac:(lia)).
  rewrite bit_length_length. Intros.
  forward_call (offset_val 56 block_pointer, block_share, 8 * (64 + tail_length)).
  fold bit_length.
  sep_apply (piece_written block_share started 56 bit_length block_pointer). rewrite template_is.
  entailer!.
Qed.

(* The place of a piece of a tail, and the tail once the piece is there. *)
Lemma tail_piece_aside : forall block_share pointer before old after piece place size,
  Zlength before = place -> Zlength old = size -> Zlength piece = size -> place + size + Zlength after <= 55 ->
  bytes_at block_share (padded_tail (before ++ old ++ after)) pointer
  |-- data_at_ block_share (tarray tuchar size) (offset_val place pointer)
      * (bytes_at block_share piece (offset_val place pointer)
         -* bytes_at block_share (padded_tail (before ++ piece ++ after)) pointer).
Proof.
  intros block_share pointer before old after piece place size before_length old_length piece_length short.
  pose proof (Zlength_nonneg after). subst place. rewrite <- (piece_of_a_tail before old after piece) by lia. subst size.
  rewrite <- piece_length. apply piece_aside; [apply Zlength_nonneg |].
  rewrite padded_tail_length; rewrite ?Zlength_app; lia.
Qed.

(* What a call to memcpy asks: its two pointers and its count, then the cells it writes. *)
Ltac arguments_of_a_copy piece_length :=
  entailer!; rewrite ?piece_length; simpl; rewrite ?offset_offset_val, ?isptr_offset_val_zero by auto; reflexivity.
Ltac cells_of_a_copy piece_length := rewrite piece_length; cancel.

Lemma body_f_block : semax_body Vprog Gprog f_shrincs_f_block f_block_spec.
Proof.
  start_function. rename H into address_length, H0 into input_length.
  assert_PROP (isptr block_pointer /\ isptr address_pointer) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [block_somewhere address_somewhere].
  forward_call (block_pointer, block_share, 38).
  assert (zeros_cut : Zrepeat Byte.zero 38 = [] ++ Zrepeat Byte.zero 22 ++ Zrepeat Byte.zero 16) by reflexivity.
  rewrite zeros_cut.
  sep_apply (tail_piece_aside block_share block_pointer [] (Zrepeat Byte.zero 22) (Zrepeat Byte.zero 16) address 0 22
    eq_refl eq_refl address_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 0 block_pointer, address_pointer, block_share, address_share, address).
  { arguments_of_a_copy address_length. }
  { cells_of_a_copy address_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share address (offset_val 0 block_pointer))).
  replace ([] ++ address ++ Zrepeat Byte.zero 16) with (address ++ Zrepeat Byte.zero 16 ++ [])
    by (rewrite app_nil_r; reflexivity).
  sep_apply (tail_piece_aside block_share block_pointer address (Zrepeat Byte.zero 16) [] input 22 16
    address_length eq_refl input_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 22 block_pointer, input_pointer, block_share, input_share, input).
  { arguments_of_a_copy input_length. }
  { cells_of_a_copy input_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share input (offset_val 22 block_pointer))).
  rewrite app_nil_r. entailer!.
Qed.

Lemma body_h_block : semax_body Vprog Gprog f_shrincs_h_block h_block_spec.
Proof.
  start_function. rename H into address_length, H0 into left_length, H1 into right_length.
  assert_PROP (isptr block_pointer /\ isptr address_pointer) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [block_somewhere address_somewhere].
  forward_call (block_pointer, block_share, 54).
  assert (zeros_cut : Zrepeat Byte.zero 54 = [] ++ Zrepeat Byte.zero 22 ++ Zrepeat Byte.zero 32) by reflexivity.
  rewrite zeros_cut.
  sep_apply (tail_piece_aside block_share block_pointer [] (Zrepeat Byte.zero 22) (Zrepeat Byte.zero 32) address 0 22
    eq_refl eq_refl address_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 0 block_pointer, address_pointer, block_share, address_share, address).
  { arguments_of_a_copy address_length. }
  { cells_of_a_copy address_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share address (offset_val 0 block_pointer))).
  replace ([] ++ address ++ Zrepeat Byte.zero 32) with (address ++ Zrepeat Byte.zero 16 ++ Zrepeat Byte.zero 16)
    by reflexivity.
  sep_apply (tail_piece_aside block_share block_pointer address (Zrepeat Byte.zero 16) (Zrepeat Byte.zero 16) left 22 16
    address_length eq_refl left_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 22 block_pointer, left_pointer, block_share, left_share, left).
  { arguments_of_a_copy left_length. }
  { cells_of_a_copy left_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share left (offset_val 22 block_pointer))).
  replace (address ++ left ++ Zrepeat Byte.zero 16) with ((address ++ left) ++ Zrepeat Byte.zero 16 ++ [])
    by (rewrite app_nil_r, <- app_assoc; reflexivity).
  assert (before_length : Zlength (address ++ left) = 38) by (rewrite Zlength_app; lia).
  sep_apply (tail_piece_aside block_share block_pointer (address ++ left) (Zrepeat Byte.zero 16) [] right 38 16
    before_length eq_refl right_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 38 block_pointer, right_pointer, block_share, right_share, right).
  { arguments_of_a_copy right_length. }
  { cells_of_a_copy right_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share right (offset_val 38 block_pointer))).
  rewrite app_nil_r, <- app_assoc. entailer!.
Qed.

Lemma body_set_chain_step : semax_body Vprog Gprog f_shrincs_set_chain_step set_chain_step_spec.
Proof.
  start_function. rename H into address_length, H0 into before_length, H1 into value_length.
  assert_PROP (isptr block_pointer) as block_somewhere by (unfold bytes_at; entailer!).
  set (index_bytes := bytes_of (big_endian 4 (Int.unsigned hash_index))).
  assert (index_length : Zlength index_bytes = 4) by (apply (big_endian_length 4)).
  assert (front_length : Zlength (sublist 0 18 address) = 18) by (rewrite Zlength_sublist; lia).
  assert (old_length : Zlength (sublist 18 22 address) = 4) by (rewrite Zlength_sublist; lia).
  assert (address_cut : address ++ before = sublist 0 18 address ++ sublist 18 22 address ++ before).
  { rewrite app_assoc, <- sublist_split, sublist_same by lia. reflexivity. }
  rewrite address_cut.
  sep_apply (tail_piece_aside block_share block_pointer (sublist 0 18 address) (sublist 18 22 address) before index_bytes
    18 4 front_length old_length index_length ltac:(lia)).
  Intros.
  forward_call (offset_val 18 block_pointer, block_share, hash_index).
  fold index_bytes.
  sep_apply (modus_ponens_wand (bytes_at block_share index_bytes (offset_val 18 block_pointer))).
  replace (sublist 0 18 address ++ index_bytes ++ before) with ((sublist 0 18 address ++ index_bytes) ++ before ++ [])
    by (rewrite app_nil_r, <- app_assoc; reflexivity).
  assert (new_length : Zlength (sublist 0 18 address ++ index_bytes) = 22) by (rewrite Zlength_app; lia).
  sep_apply (tail_piece_aside block_share block_pointer (sublist 0 18 address ++ index_bytes) before [] value 22 16
    new_length before_length value_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 22 block_pointer, value_pointer, block_share, value_share, value).
  { arguments_of_a_copy value_length. }
  { cells_of_a_copy value_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share value (offset_val 22 block_pointer))).
  rewrite app_nil_r. entailer!. apply derives_refl.
Qed.

Lemma value_of_a_block : forall address value, Zlength address = 22 -> Zlength value = 16 ->
  sublist 22 (22 + 16) (padded_tail (address ++ value)) = value.
Proof.
  intros address value address_length value_length. unfold padded_tail. rewrite <- app_assoc.
  rewrite sublist_app2 by lia. rewrite address_length. change (22 - 22) with 0. change (22 + 16 - 22) with 16.
  rewrite sublist_app1, sublist_same by lia. reflexivity.
Qed.

Lemma body_chain_value : semax_body Vprog Gprog f_shrincs_chain_value chain_value_spec.
Proof.
  start_function. rename H into address_length, H0 into value_length.
  assert_PROP (isptr block_pointer) as block_somewhere by (unfold bytes_at; entailer!).
  assert (block_length : Zlength (padded_tail (address ++ value)) = 64)
    by (apply padded_tail_length; rewrite Zlength_app; lia).
  rewrite (bytes_cut_in_three block_share (padded_tail (address ++ value)) 22 (22 + 16)) by lia.
  rewrite value_of_a_block by assumption. Intros.
  forward_call (value_pointer, offset_val 22 block_pointer, value_share, block_share, value).
  { arguments_of_a_copy value_length. }
  { cells_of_a_copy value_length. }
  entailer!.
  rewrite (bytes_cut_in_three block_share (padded_tail (address ++ value)) 22 (22 + 16)) by lia.
  rewrite value_of_a_block by assumption. cancel.
Qed.

(* The two bytes of the counter, stored one by one. *)
Lemma counter_bytes : forall counter, 0 <= counter < 2 ^ 16 ->
  bytes_of (big_endian 2 counter) = [byte_of_number counter 1; byte_of_number counter 0] /\
  Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.shr (Int.repr counter) (Int.repr 8)))) = Vubyte (byte_of_number counter 1) /\
  Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr counter))) = Vubyte (byte_of_number counter 0).
Proof.
  intros counter range. change (2 ^ 16) with 65536 in range.
  split; [rewrite big_endian_bytes; reflexivity |].
  rewrite !Int.zero_ext_idem by lia.
  assert (counter_word : Int.unsigned (Int.repr counter) = counter) by (rewrite Int.unsigned_repr by rep_lia; reflexivity).
  assert (shifted : Int.shr (Int.repr counter) (Int.repr 8) = Int.shru (Int.repr counter) (Int.repr 8)).
  { rewrite Int.shr_div_two_p, Int.shru_div_two_p, counter_word, Int.signed_repr by rep_lia. reflexivity. }
  rewrite shifted, (byte_of_word (Int.repr counter) 1 8), last_byte_of_word, counter_word by lia.
  split; reflexivity.
Qed.

Lemma two_bytes_stored : forall place first second bytes, 0 <= place -> place + 2 <= Zlength bytes ->
  upd_Znth (place + 1) (upd_Znth place (map Vubyte bytes) (Vubyte first)) (Vubyte second)
  = map Vubyte (with_piece place [first; second] bytes).
Proof.
  intros place first second bytes place_nonnegative inside.
  rewrite !upd_Znth_map. f_equal. unfold with_piece. change (Zlength [first; second]) with 2. list_solve.
Qed.

Lemma body_grind_block : semax_body Vprog Gprog f_shrincs_grind_block grind_block_spec.
Proof.
  start_function. rename H into address_length, H0 into digest_length, H1 into counter_range.
  parameter_cut_to_its_size.
  assert_PROP (isptr block_pointer /\ isptr address_pointer) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [block_somewhere address_somewhere].
  set (front := sublist 0 10 address).
  assert (front_length : Zlength front = 10) by (unfold front; rewrite Zlength_sublist; lia).
  forward_call (block_pointer, block_share, 52).
  assert (zeros_cut : Zrepeat Byte.zero 52 = [] ++ Zrepeat Byte.zero 10 ++ Zrepeat Byte.zero 42) by reflexivity.
  rewrite zeros_cut.
  sep_apply (tail_piece_aside block_share block_pointer [] (Zrepeat Byte.zero 10) (Zrepeat Byte.zero 42) front 0 10
    eq_refl eq_refl front_length ltac:(cbn; lia)).
  rewrite (bytes_cut_in_two address_share address 10) by lia. fold front. Intros.
  forward_call (offset_val 0 block_pointer, address_pointer, block_share, address_share, front).
  { arguments_of_a_copy front_length. }
  { cells_of_a_copy front_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share front (offset_val 0 block_pointer))).
  replace ([] ++ front ++ Zrepeat Byte.zero 42) with (front ++ Zrepeat Byte.zero 32 ++ Zrepeat Byte.zero 10)
    by reflexivity.
  sep_apply (tail_piece_aside block_share block_pointer front (Zrepeat Byte.zero 32) (Zrepeat Byte.zero 10) digest 10 32
    front_length eq_refl digest_length ltac:(cbn; lia)).
  Intros.
  forward_call (offset_val 10 block_pointer, digest_pointer, block_share, digest_share, digest).
  { arguments_of_a_copy digest_length. }
  { cells_of_a_copy digest_length. }
  sep_apply (modus_ponens_wand (bytes_at block_share digest (offset_val 10 block_pointer))).
  replace (front ++ digest ++ Zrepeat Byte.zero 10)
    with ((front ++ digest ++ Zrepeat Byte.zero 8) ++ Zrepeat Byte.zero 2 ++ [])
    by (rewrite app_nil_r, <- !app_assoc; reflexivity).
  set (before := front ++ digest ++ Zrepeat Byte.zero 8).
  assert (before_length : Zlength before = 50)
    by (unfold before; rewrite !Zlength_app, front_length, digest_length; reflexivity).
  set (block := padded_tail (before ++ Zrepeat Byte.zero 2 ++ [])).
  assert (block_length : Zlength block = 64)
    by (apply padded_tail_length; rewrite Zlength_app, before_length; cbn; lia).
  rewrite <- (block_bytes block_share block) by exact block_length.
  forward. forward. forward.
  change (10 + (32 + (8 + 2)) - 2) with 50.
  destruct (counter_bytes counter counter_range) as (counter_is & first_stored & second_stored).
  rewrite first_stored, second_stored, two_bytes_stored by lia.
  assert (counted : with_piece 50 [byte_of_number counter 1; byte_of_number counter 0] block
      = padded_tail (grind_tail address digest counter)).
  { unfold block. rewrite <- before_length, piece_of_a_tail by reflexivity. f_equal.
    unfold grind_tail. rewrite counter_is, app_nil_r. unfold before, front. rewrite <- !app_assoc. reflexivity. }
  rewrite counted, block_bytes by (apply padded_tail_length; rewrite grind_tail_length by assumption; lia).
  rewrite (bytes_cut_in_two address_share address 10) by lia. fold front.
  entailer!.
Qed.

(* ---- The hashes of a key in memory ---- *)

(* A block and a value not written yet, seen as cells. *)
Lemma block_cells : forall block_share pointer,
  data_at_ block_share t_block pointer = data_at_ block_share (tarray tuchar 64) pointer.
Proof. intros. apply block_is_its_bytes. Qed.

Lemma hash_value_cells : forall value_share pointer,
  data_at_ value_share t_hash_value pointer = data_at_ value_share (tarray tuchar 16) pointer.
Proof. intros. apply hash_value_is_its_bytes. Qed.

Definition engine_of (hashes : val) : val := field_address t_tweakable_hash (DOT _hashing) hashes.
Definition seeded_of (hashes : val) : val := field_address t_tweakable_hash (DOT _seeded_state) hashes.

Lemma hashes_cut : forall hashes_share (engine_fields : val * val) (words : list val) hashes,
  data_at hashes_share t_tweakable_hash (engine_fields, words) hashes
  = (data_at hashes_share t_hash_engine engine_fields (engine_of hashes)
     * data_at hashes_share t_state words (seeded_of hashes))%logic.
Proof.
  intros. unfold engine_of, seeded_of.
  unfold_data_at (data_at hashes_share t_tweakable_hash _ hashes).
  rewrite (field_at_data_at _ _ (DOT _hashing)), (field_at_data_at _ _ (DOT _seeded_state)). reflexivity.
Qed.

Lemma hashes_opened : forall hashes_share pk_seed hashes,
  hashes_at hashes_share pk_seed hashes
  = (!! (Zlength pk_seed = 16) &&
     (engine_at hashes_share (engine_of hashes)
      * data_at hashes_share t_state (stored_words (seeded_state pk_seed)) (seeded_of hashes)))%logic.
Proof.
  intros. unfold hashes_at, engine_at. apply pred_ext.
  - Intros engine compressions. rewrite hashes_cut. Exists engine compressions. entailer!.
  - Intros engine compressions. Exists engine compressions. rewrite hashes_cut. entailer!.
Qed.

Ltac place_in_the_hashes :=
  entailer!; unfold engine_of, seeded_of; rewrite ?field_address_offset by auto with field_compatible;
  simpl; rewrite ?offset_offset_val, ?isptr_offset_val_zero by auto; reflexivity.

Lemma body_tweakable_init : semax_body Vprog Gprog f_shrincs_tweakable_init tweakable_init_spec.
Proof.
  start_function. rename H into seed_length.
  change (data_at_ hashes_share t_tweakable_hash hashes) with (data_at hashes_share t_tweakable_hash
    ((Vundef, Vundef), Zrepeat Vundef 8) hashes).
  assert_PROP (field_compatible t_tweakable_hash [] hashes) as fits by entailer!.
  rewrite hashes_cut. Intros.
  forward_call (engine_of hashes, hashes_share, engine).
  { place_in_the_hashes. }
  change (data_at_ Tsh (Tstruct _shrincs_block noattr) v_seed_block)
    with (data_at_ Tsh t_block v_seed_block).
  rewrite block_cells.
  forward_call (v_seed_block, Tsh, Byte.zero, 64).
  assert (seed_block_is : with_piece 0 pk_seed (Zrepeat Byte.zero 64) = pk_seed ++ Zrepeat Byte.zero 48).
  { unfold with_piece. rewrite sublist_nil, seed_length. reflexivity. }
  sep_apply (piece_aside Tsh (Zrepeat Byte.zero 64) 0 pk_seed v_seed_block ltac:(lia)
    ltac:(rewrite seed_length; cbn; lia)).
  Intros.
  forward_call (offset_val 0 v_seed_block, seed_pointer, Tsh, seed_share, pk_seed).
  { arguments_of_a_copy seed_length. }
  sep_apply (piece_written Tsh (Zrepeat Byte.zero 64) 0 pk_seed v_seed_block). rewrite seed_block_is.
  unfold initial_state_in_memory.
  forward_call (seeded_of hashes, gv _SHRINCS_INITIAL_STATE, hashes_share, Ers, initial_hash).
  { place_in_the_hashes. }
  assert (seed_block_whole : whole_block (pk_seed ++ Zrepeat Byte.zero 48))
    by (unfold whole_block; rewrite Zlength_app, seed_length; reflexivity).
  forward_call (engine_of hashes, seeded_of hashes, v_seed_block, hashes_share, hashes_share, Tsh, initial_hash,
    pk_seed ++ Zrepeat Byte.zero 48, gv).
  { place_in_the_hashes. }
  rewrite <- hash_of_one_block by exact seed_block_whole. fold (seeded_state pk_seed).
  rewrite hashes_opened. unfold initial_state_in_memory.
  sep_apply (bytes_to_overwrite Tsh (pk_seed ++ Zrepeat Byte.zero 48) 64 v_seed_block seed_block_whole).
  rewrite <- block_cells.
  entailer!.
Qed.

Lemma hashes_somewhere : forall hashes_share pk_seed hashes,
  hashes_at hashes_share pk_seed hashes
  |-- !! (Zlength pk_seed = 16 /\ field_compatible t_tweakable_hash [] hashes).
Proof. intros. unfold hashes_at. Intros engine compressions. entailer!. Qed.

Lemma body_hash_blocks_of : semax_body Vprog Gprog f_shrincs_hash_blocks_of hash_blocks_of_spec.
Proof.
  start_function. rename H into blocks_whole.
  assert_PROP (Zlength pk_seed = 16 /\ field_compatible t_tweakable_hash [] hashes) as facts
    by (sep_apply (hashes_somewhere hashes_share pk_seed hashes); entailer!).
  destruct facts as [seed_length fits].
  rewrite hashes_opened. Intros.
  forward_call (engine_of hashes, seeded_of hashes, blocks_pointer, outputs, hashes_share, hashes_share, blocks_share,
    outputs_share, seeded_state pk_seed, blocks, gv).
  { place_in_the_hashes. }
  rewrite hashes_opened. entailer!.
Qed.

Lemma body_hash_blocks : semax_body Vprog Gprog f_shrincs_hash_blocks hash_blocks_spec.
Proof.
  start_function.
  forward_call (hashes, blocks_pointer, outputs, hashes_share, blocks_share, outputs_share, pk_seed, blocks, gv).
  entailer!.
Qed.

(* ---- H and H_grind ---- *)

Lemma concat_of_one : forall block : list byte, concat [block] = block.
Proof. intros. cbn [concat]. apply app_nil_r. Qed.

Lemma body_node_hash : semax_body Vprog Gprog f_shrincs_node_hash node_hash_spec.
Proof.
  start_function. rename H into address_length, H0 into left_length, H1 into right_length.
  assert_PROP (Zlength pk_seed = 16) as seed_length
    by (sep_apply (hashes_somewhere hashes_share pk_seed hashes); entailer!).
  assert (children_length : Zlength (left ++ right) = 32) by (rewrite Zlength_app; lia).
  change (data_at_ Tsh (Tstruct _shrincs_block noattr) v_block) with (data_at_ Tsh t_block v_block).
  change (data_at_ Tsh (Tstruct _shrincs_hash_value noattr) v_value) with (data_at_ Tsh t_hash_value v_value).
  rewrite block_cells, hash_value_cells.
  forward_call (v_block, address_pointer, left_pointer, right_pointer, Tsh, address_share, left_share, right_share,
    address, left, right).
  set (block := padded_tail (address ++ left ++ right)) in *.
  assert (block_length : Zlength block = 64) by (apply padded_tail_length; rewrite Zlength_app; lia).
  rewrite <- (concat_of_one block).
  forward_call (hashes, v_block, v_value, hashes_share, Tsh, Tsh, pk_seed, [block], gv).
  cbn [map]. rewrite !concat_of_one.
  assert (value_is : block_hash (seeded_state pk_seed) block = tweakable_hash_bytes pk_seed address (left ++ right))
    by (apply tweakable_hash_of_a_block; (assumption || lia)).
  assert (value_length : Zlength (block_hash (seeded_state pk_seed) block) = 16) by apply block_hash_length.
  rewrite value_is in *.
  forward_call (output, v_value, output_share, Tsh, tweakable_hash_bytes pk_seed address (left ++ right)).
  sep_apply (bytes_to_overwrite Tsh block 64 v_block block_length).
  sep_apply (bytes_to_overwrite Tsh _ 16 v_value value_length).
  rewrite <- block_cells, <- hash_value_cells.
  entailer!.
Qed.

Lemma body_grind_hash : semax_body Vprog Gprog f_shrincs_grind_hash grind_hash_spec.
Proof.
  start_function. rename H into address_length, H0 into digest_length, H1 into counter_range.
  parameter_cut_to_its_size.
  assert_PROP (Zlength pk_seed = 16) as seed_length
    by (sep_apply (hashes_somewhere hashes_share pk_seed hashes); entailer!).
  change (data_at_ Tsh (Tstruct _shrincs_block noattr) v_block) with (data_at_ Tsh t_block v_block).
  change (data_at_ Tsh (Tstruct _shrincs_hash_value noattr) v_value) with (data_at_ Tsh t_hash_value v_value).
  rewrite block_cells, hash_value_cells.
  forward_call (v_block, address_pointer, digest_pointer, Tsh, address_share, digest_share, address, digest, counter).
  set (block := padded_tail (grind_tail address digest counter)) in *.
  assert (block_length : Zlength block = 64)
    by (apply padded_tail_length; rewrite grind_tail_length by assumption; lia).
  rewrite <- (concat_of_one block).
  forward_call (hashes, v_block, v_value, hashes_share, Tsh, Tsh, pk_seed, [block], gv).
  cbn [map]. rewrite !concat_of_one.
  assert (value_is : block_hash (seeded_state pk_seed) block = grind_hash_bytes pk_seed address digest counter)
    by (apply grind_hash_of_a_block; assumption).
  assert (value_length : Zlength (block_hash (seeded_state pk_seed) block) = 16) by apply block_hash_length.
  rewrite value_is in *.
  forward_call (output, v_value, output_share, Tsh, grind_hash_bytes pk_seed address digest counter).
  sep_apply (bytes_to_overwrite Tsh block 64 v_block block_length).
  sep_apply (bytes_to_overwrite Tsh _ 16 v_value value_length).
  rewrite <- block_cells, <- hash_value_cells.
  entailer!.
Qed.

(* ---- T: an input of several blocks ---- *)

Lemma sha256_length : forall message, Zlength (sha256_bytes message) = 32.
Proof.
  intros. exact (first_words_length (hash_blocks initial_hash (pad (byte_values message))) 8 ltac:(lia)).
Qed.

Lemma body_compress_values : semax_body Vprog Gprog f_shrincs_compress_values compress_values_spec.
Proof.
  start_function. rename H into address_length, H0 into input_short.
  assert_PROP (Zlength pk_seed = 16 /\ field_compatible t_tweakable_hash [] hashes) as facts
    by (sep_apply (hashes_somewhere hashes_share pk_seed hashes); entailer!).
  destruct facts as [seed_length fits].
  assert_PROP (isptr address_pointer) as address_somewhere by (unfold bytes_at; entailer!).
  rewrite hashes_opened. Intros.
  set (seed_block := pk_seed ++ Zrepeat Byte.zero 48).
  assert (seed_block_length : Zlength seed_block = 64) by (unfold seed_block; rewrite Zlength_app, seed_length; reflexivity).
  forward_call (v_stream, seeded_of hashes, Tsh, hashes_share, seeded_state pk_seed, seed_block).
  { rewrite seed_block_length. place_in_the_hashes. }
  { rewrite seed_block_length. reflexivity. }
  rewrite <- (part_with_bytes address_share address address_pointer) by lia.
  forward_call (v_stream, engine_of hashes, address_pointer, Tsh, hashes_share, address_share, seed_block, address, gv).
  { rewrite address_length. place_in_the_hashes. }
  forward_call (v_stream, engine_of hashes, input_pointer, Tsh, hashes_share, input_share, seed_block ++ address, input,
    gv).
  { place_in_the_hashes. }
  set (message := (seed_block ++ address) ++ input) in *.
  assert (message_short : Zlength message < 2 ^ 61)
    by (unfold message; rewrite !Zlength_app, seed_block_length, address_length; lia).
  forward_call (v_stream, engine_of hashes, v_digest, Tsh, hashes_share, Tsh, message, gv).
  { place_in_the_hashes. }
  assert (digest_length : Zlength (sha256_bytes message) = 32) by apply sha256_length.
  assert (value_is : sublist 0 16 (sha256_bytes message) = tweakable_hash_bytes pk_seed address input).
  { unfold sha256_bytes, tweakable_hash_bytes, tweakable_hash, message, seed_block.
    rewrite <- !app_assoc, !byte_values_app. unfold sublist, bytes_of. rewrite firstn_map. reflexivity. }
  assert (value_length : Zlength (sublist 0 16 (sha256_bytes message)) = 16) by (rewrite Zlength_sublist; lia).
  rewrite (bytes_cut_in_two Tsh (sha256_bytes message) 16) by lia. Intros.
  rewrite value_is in *.
  forward_call (output, v_digest, output_share, Tsh, tweakable_hash_bytes pk_seed address input).
  assert (digest_joined : bytes_at Tsh (tweakable_hash_bytes pk_seed address input) v_digest
      * bytes_at Tsh (sublist 16 (Zlength (sha256_bytes message)) (sha256_bytes message)) (offset_val 16 v_digest)
    |-- data_at_ Tsh (tarray tuchar 32) v_digest).
  { rewrite <- value_is, <- bytes_cut_in_two by lia. apply bytes_to_overwrite. exact digest_length. }
  sep_apply digest_joined.
  rewrite hashes_opened, (part_with_bytes address_share address address_pointer) by lia.
  entailer!.
Qed.
