(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* WOTS+C in C (src/wots.h): the public key that the signature of a leaf implies is the one of the BIP, and a counter
   that does not give the constant sum is refused. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful ProgramIndexes ProgramSha256 ProgramStandardLibrary ProgramStream
  ProgramTweakable ChainOrder ProgramChains ProgramWotsC ProgramProved ParameterSizes HashFacts BigEndian Cells
  VerifStream VerifDigest VerifAddresses VerifTweakable VerifChains StatefulFacts.
Local Open Scope Z_scope.

Lemma steps_left_length : forall last_index starts, Zlength (steps_left last_index starts) = Zlength starts.
Proof. intros. unfold steps_left. apply Zlength_map. Qed.

Lemma body_remaining_steps : semax_body Vprog wots_c_counts_on f_shrincs_remaining_steps remaining_steps_spec.
Proof.
  start_function. rename H into short, H0 into last_byte, H1 into below.
  pose proof (Zlength_nonneg starts) as some_starts. pose proof (steps_left_length last_index starts) as same_length.
  forward_for_simple_bound (Zlength starts) (EX done : Z,
    PROP ()
    LOCAL (temp _step_counts steps; temp _start_indexes starts_pointer;
           temp _chain_count (Vlong (Int64.repr (Zlength starts))); temp _last_index (Vint (Int.repr last_index)))
    SEP (data_at steps_share (tarray tuchar (Zlength starts))
           (cells (sublist 0 done (steps_left last_index starts)) (Zlength starts)) steps;
         bytes_at starts_share starts starts_pointer))%assert.
  - rewrite sublist_nil, cells_none. entailer!.
  - rename i into done, H into inside. rewrite Forall_Znth in below. specialize (below done inside).
    unfold bytes_at. forward.
    { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_map by lia. forward.
    assert (left_is : Znth done (steps_left last_index starts) = Byte.repr (last_index - Byte.unsigned (Znth done starts)))
      by (unfold steps_left; rewrite Znth_map by lia; reflexivity).
    assert (so_far : Zlength (sublist 0 done (steps_left last_index starts)) = done) by (rewrite Zlength_sublist; lia).
    unfold bytes_at. entailer!. apply derives_refl'. f_equal.
    rewrite (sublist_split 0 done (done + 1)), (sublist_len_1 done), left_is by lia.
    rewrite <- cells_step by lia. rewrite so_far. f_equal.
    rewrite Int.zero_ext_idem by lia. apply stored_byte. rep_lia.
  - rewrite sublist_same, cells_full by lia. unfold bytes_at. rewrite same_length. entailer!.
Qed.

(* ---- The public key ---- *)

Lemma indexes_are_low : forall grind_hash indexes, wots_c_constant_sum_indexes grind_hash = Some indexes ->
  chain_indexes indexes /\ indexes = base2b grind_hash chain_bits wots_c_chains.
Proof.
  intros grind_hash indexes found. unfold wots_c_constant_sum_indexes in found.
  destruct (Nat.eqb _ _); [| discriminate]. injection found as same. subst indexes. split; [| reflexivity]. split.
  - unfold base2b. rewrite length_map, length_seq. reflexivity.
  - apply Forall_forall. intros index member. apply (base2b_bound _ _ _ _ member).
Qed.

Lemma stored_indexes : forall indexes, chain_indexes indexes -> stored indexes = map Vubyte (bytes_of indexes).
Proof.
  intros indexes [_ low]. unfold stored, bytes_of. rewrite map_map. apply map_ext_in. intros index member.
  rewrite Forall_forall in low. specialize (low index member). unfold Vubyte. rewrite Byte.unsigned_repr by rep_lia.
  reflexivity.
Qed.

Lemma grind_hash_length : forall pk_seed address digest counter,
  Zlength (grind_hash_bytes pk_seed address digest counter) = 16.
Proof.
  intros. rewrite <- (bytes_of_byte_values (grind_hash_bytes pk_seed address digest counter)).
  unfold bytes_of at 1. rewrite Zlength_map, Zlength_correct, byte_values_of_grind_hash. unfold grind_hash.
  rewrite length_firstn. unfold sha256, digest_bytes. cbn [flat_map]. rewrite !length_app.
  unfold big_endian. rewrite !length_map, !length_rev, !length_seq. reflexivity.
Qed.

Lemma values_walked_whole : forall pk_seed walk values, good_values walk values ->
  Forall (fun value => Zlength value = 16) (values_walked pk_seed walk values).
Proof.
  intros pk_seed walk values [value_count value_lengths]. rewrite Forall_Znth in value_lengths.
  unfold values_walked. apply Forall_map, Forall_forall. intros chain member. apply in_upto in member.
  change (Zlength (value_after pk_seed walk values (steps_of walk chain) chain) = 16).
  unfold value_after. apply walked_length, value_lengths. lia.
Qed.

Lemma body_wots_c_public_key_from_signature : semax_body Vprog wots_c_counts_on
  f_shrincs_wots_c_public_key_from_signature wots_c_public_key_from_signature_spec.
Proof.
  start_function. rename H into counter_range, H0 into values_length, H1 into digest_length, H2 into height_range,
    H3 into index_range.
  parameter_cut_to_its_size.
  set (grind_address := bytes_of (wots_c_grind_address height index)).
  assert (grind_address_length : Zlength grind_address = 22) by apply pack_address_length.
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_grind_address) with (data_at_ Tsh t_address v_grind_address).
  forward_call (v_grind_address, leaf, Tsh, leaf_share, height, index).
  fold grind_address.
  forward_call (hashes, v_grind_hash, v_grind_address, digest_pointer, hashes_share, Tsh, Tsh, digest_share, pk_seed,
    grind_address, digest, counter, gv).
  set (ground := grind_hash_bytes pk_seed grind_address digest counter).
  assert (ground_length : Zlength ground = 16) by apply grind_hash_length.
  rewrite (bytes_of_length Tsh ground 16 v_grind_hash ground_length).
  forward_call (v_start_indexes, v_grind_hash, Tsh, Tsh, ground).
  pose proof (wots_c_key_of_the_bip pk_seed counter chain_values digest height index counter_range) as key_is.
  fold grind_address ground in key_is.
  assert (answer_is : constant_sum_found (byte_values ground)
      = match wots_c_constant_sum_indexes (byte_values ground) with Some _ => true | None => false end) by reflexivity.
  sep_apply (address_forgotten grind_address v_grind_address grind_address_length).
  destruct (wots_c_constant_sum_indexes (byte_values ground)) as [indexes |] eqn: found; cbn [Datatypes.option_map] in key_is;
    rewrite answer_is; clear answer_is.
  { change (if true then Int.one else Int.zero) with Int.one.
    forward_if; [discriminate |].
    destruct (indexes_are_low _ _ found) as [low indexes_are].
    rewrite <- indexes_are, stored_indexes by exact low.
    assert (starts_length : Zlength (bytes_of indexes) = 32)
      by (unfold bytes_of; rewrite Zlength_map, Zlength_correct, (proj1 low); reflexivity).
    rewrite <- (bytes_of_length Tsh (bytes_of indexes) 32 v_start_indexes starts_length).
    forward_call (v_step_counts, v_start_indexes, Tsh, Tsh, bytes_of indexes, 15).
    { rewrite starts_length. entailer!. }
    { rewrite starts_length. cancel. }
    { unfold bytes_of. apply Forall_map, Forall_forall. intros index_value member.
      destruct low as [_ low]. rewrite Forall_forall in low. specialize (low index_value member).
      change (Byte.unsigned (Byte.repr (Z.of_nat index_value)) <= 15).
      rewrite Byte.unsigned_repr by rep_lia. lia. }
    change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_key_address) with (data_at_ Tsh t_address v_key_address).
    forward_call (v_key_address, leaf, Tsh, leaf_share, height, index, Int.repr 0).
    change (Int.unsigned (Int.repr 0)) with 0.
    forward. forward. forward. forward. forward. forward.
    set (walk := walk_of_leaf height index indexes v_key_address v_start_indexes v_step_counts).
    pose proof (walk_of_leaf_is_good height index indexes v_key_address v_start_indexes v_step_counts low) as good.
    fold walk in good.
    assert (chains : chain_count walk = 32) by exact starts_length.
    assert (walk_there : data_at Tsh (Tstruct _shrincs_chain_walk noattr)
          (v_key_address, (Vlong (Int64.repr (Int.unsigned (Int.repr 32))), (v_start_indexes, (v_step_counts,
            (Vlong (Int64.repr (Int.unsigned (Int.repr 32))), Vint (Int.repr 0)))))) v_walk
        * bytes_at Tsh (bytes_of (wots_c_hash_address height index 0 0)) v_key_address
        * bytes_at Tsh (bytes_of indexes) v_start_indexes
        * bytes_at Tsh (steps_left 15 (bytes_of indexes)) v_step_counts
        |-- walk_at walk v_walk).
    { unfold walk_at. rewrite chains. change (Int.unsigned (Int.repr 32)) with 32. unfold walk, walk_of_leaf.
      cbn [walk_struct_share walk_bytes_share walk_key walk_starts walk_steps walk_chains_per_key walk_key_pointer
           walk_starts_pointer walk_steps_pointer]. cancel. }
    sep_apply walk_there. clear walk_there.
    (* The values of the signature, copied: the walk writes over them. *)
    assert_PROP (field_compatible (tarray t_hash_value 32) [] v_chain_tips) as tips_fit by entailer!.
    change (data_at_ Tsh (tarray (Tstruct _shrincs_hash_value noattr) 32) v_chain_tips)
      with (data_at_ Tsh (tarray t_hash_value 32) v_chain_tips).
    rewrite (cells_of_an_object Tsh (tarray t_hash_value 32) 512) by (reflexivity || lia || assumption).
    forward_call (v_chain_tips, values_pointer, Tsh, values_share, chain_values).
    { rewrite values_length. entailer!. }
    { rewrite values_length. cancel. }
    set (values := value_pieces 32 chain_values).
    assert (values_good : good_values walk values).
    { split; [rewrite chains; apply value_pieces_length; lia | apply value_pieces_whole; [lia | exact values_length]]. }
    replace (bytes_at Tsh chain_values v_chain_tips) with (bytes_at Tsh (concat values) v_chain_tips)
      by (unfold values; rewrite value_pieces_joined by (lia || exact values_length); reflexivity).
    forward_call (hashes, v_walk, v_chain_tips, hashes_share, Tsh, pk_seed, walk, values, gv).
    set (tips := concat (values_walked pk_seed walk values)).
    assert (tips_length : Zlength tips = 512).
    { unfold tips. rewrite (concat_of_same_size _ 16 (values_walked_whole pk_seed walk values values_good)).
      unfold values_walked. rewrite Zlength_map, upto_length, chains by lia. reflexivity. }
    change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_public_key_address)
      with (data_at_ Tsh t_address v_public_key_address).
    forward_call (v_public_key_address, leaf, Tsh, leaf_share, height, index).
    set (key_address := bytes_of (wots_c_public_key_address height index)).
    assert (key_address_length : Zlength key_address = 22) by apply pack_address_length.
    rewrite <- (part_with_bytes Tsh tips v_chain_tips) by lia.
    forward_call (hashes, public_key, v_public_key_address, v_chain_tips, hashes_share, key_share, Tsh, Tsh, pk_seed,
      key_address, tips, gv).
    { rewrite tips_length. entailer!. simpl. rewrite isptr_offset_val_zero by exact (proj1 tips_fit). reflexivity. }
    rewrite (part_with_bytes Tsh tips v_chain_tips) by lia.
    assert (key_reached : tweakable_hash_bytes pk_seed key_address tips
        = bytes_of (tweakable_hash (byte_values pk_seed) (wots_c_public_key_address height index)
            (concat (chain_tips pk_seed height index indexes chain_values)))).
    { unfold tweakable_hash_bytes, tips, walk, values. rewrite leaf_walked by assumption. unfold key_address.
      unfold wots_c_public_key_address at 1. rewrite byte_values_of_an_address. reflexivity. }
    (* The stack is given back. *)
    sep_apply (address_forgotten key_address v_public_key_address key_address_length).
    sep_apply (bytes_to_overwrite Tsh tips 512 v_chain_tips tips_length).
    rewrite <- (cells_of_an_object Tsh (tarray t_hash_value 32) 512) by (reflexivity || lia || assumption).
    unfold walk_at. rewrite chains. unfold walk, walk_of_leaf.
    cbn [walk_struct_share walk_bytes_share walk_key walk_starts walk_steps walk_chains_per_key walk_key_pointer
         walk_starts_pointer walk_steps_pointer]. Intros.
    sep_apply (address_forgotten (bytes_of (wots_c_hash_address height index 0 0)) v_key_address
      ltac:(apply pack_address_length)).
    sep_apply (bytes_to_overwrite Tsh (bytes_of indexes) 32 v_start_indexes starts_length).
    sep_apply (bytes_to_overwrite Tsh (steps_left 15 (bytes_of indexes)) 32 v_step_counts
      ltac:(rewrite steps_left_length; exact starts_length)).
    forward. rewrite key_is. unfold found_at, is_found. rewrite <- key_reached. entailer!. }
  (* The counter is refused. *)
  change (if false then Int.one else Int.zero) with Int.zero.
  forward_if; [| exfalso; apply H; reflexivity].
  forward. rewrite key_is. unfold found_at, is_found. entailer!.
Qed.
