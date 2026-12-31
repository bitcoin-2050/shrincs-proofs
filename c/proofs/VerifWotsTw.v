(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* WOTS-TW in C (src/wots.h): the public key that a signature implies, for a key pair of a tree of the hypertree, is the
   one of the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful SpecificationStateless ProgramIndexes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ChainOrder ProgramChains ProgramWotsC ProgramStatelessAddresses ProgramWotsTw ProgramProved
  HashFacts
  BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable VerifChains StatefulFacts VerifWotsC.
Local Open Scope Z_scope.

(* ---- One chain ---- *)

Lemma step_address_in_tree : forall layer tree_address keypair_index chain step,
  byte_values (step_address (bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0)) chain step)
  = wots_tw_hash_address layer tree_address keypair_index chain step.
Proof.
  intros. unfold step_address, wots_tw_hash_address, pack_address.
  assert (front : sublist 0 14 (bytes_of (big_endian 1 layer ++ big_endian 8 tree_address ++ big_endian 1 0
        ++ big_endian 4 keypair_index ++ big_endian 4 0 ++ big_endian 4 0))
      = bytes_of (big_endian 1 layer ++ big_endian 8 tree_address ++ big_endian 1 0 ++ big_endian 4 keypair_index)).
  { rewrite !bytes_of_app. rewrite !app_assoc. rewrite <- app_assoc.
    rewrite sublist_app1 by (rewrite ?Zlength_app, ?big_endian_length; lia).
    apply sublist_same; [reflexivity |]. rewrite !Zlength_app, !big_endian_length. reflexivity. }
  rewrite front, !bytes_of_app, !byte_values_app, !byte_values_of_big_endian, <- !app_assoc. reflexivity.
Qed.

Lemma walked_in_tree : forall pk_seed layer tree_address keypair_index chain start value count, 0 <= chain ->
  0 <= start ->
  byte_values (walked pk_seed (bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0)) chain start value
    count)
  = wots_tw_chain_iter (byte_values value) (Z.to_nat start) (Z.to_nat start + count) (byte_values pk_seed) layer
      tree_address keypair_index (Z.to_nat chain).
Proof.
  intros pk_seed layer tree_address keypair_index chain start value count chain_low start_low. unfold wots_tw_chain_iter.
  replace (Z.to_nat start + count - Z.to_nat start)%nat with count by lia.
  induction count as [| count induction_hypothesis]; [reflexivity |].
  cbn [walked]. rewrite byte_values_of_tweakable_hash, step_address_in_tree, induction_hypothesis.
  rewrite seq_S, fold_left_app. cbn [fold_left]. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. reflexivity.
Qed.

(* ---- The chains of a key pair ---- *)

Definition key_pair_indexes (indexes : list nat) : Prop :=
  length indexes = 35%nat /\ Forall (fun index => index < 16)%nat indexes.

(* The indexes of a message stay in their chains, those of the checksum included. *)
Lemma message_indexes_are_low : forall message, key_pair_indexes (wots_tw_message_to_indexes message).
Proof.
  intros message. unfold wots_tw_message_to_indexes. split.
  - rewrite length_app. unfold base2b. rewrite !length_map, length_rev, !length_seq. reflexivity.
  - apply Forall_app. split; apply Forall_forall; intros index member.
    + apply (base2b_bound _ _ _ _ member).
    + apply in_map_iff in member. destruct member as (shift_index & is_index & _). subst index.
      apply Nat.mod_upper_bound. discriminate.
Qed.

(* The walk of the 35 chains of a key pair, from the indexes of the message to the last one. *)
Definition walk_of_key_pair (layer tree_address keypair_index : Z) (indexes : list nat) (key starts steps : val)
    : key_walk := {|
  walk_key := bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0);
  walk_starts := bytes_of indexes;
  walk_steps := steps_left 15 (bytes_of indexes);
  walk_chains_per_key := 35;
  walk_key_pointer := key;
  walk_starts_pointer := starts;
  walk_steps_pointer := steps;
  walk_struct_share := Tsh;
  walk_bytes_share := Tsh |}.

Lemma start_of_key_pair : forall layer tree_address keypair_index indexes key starts steps chain,
  key_pair_indexes indexes -> 0 <= chain < 35 ->
  start_of (walk_of_key_pair layer tree_address keypair_index indexes key starts steps) chain
  = Z.of_nat (nth (Z.to_nat chain) indexes 0%nat) /\
  steps_of (walk_of_key_pair layer tree_address keypair_index indexes key starts steps) chain
  = 15 - Z.of_nat (nth (Z.to_nat chain) indexes 0%nat) /\ (nth (Z.to_nat chain) indexes 0 < 16)%nat.
Proof.
  intros layer tree_address keypair_index indexes key starts steps chain [count low] inside.
  assert (small : (nth (Z.to_nat chain) indexes 0 < 16)%nat) by (rewrite Forall_nth in low; apply low; lia).
  assert (byte_is : Znth chain (bytes_of indexes) = Byte.repr (Z.of_nat (nth (Z.to_nat chain) indexes 0%nat))).
  { unfold bytes_of. rewrite Znth_map by (rewrite Zlength_correct; lia). f_equal. f_equal.
    rewrite <- nth_Znth by (rewrite Zlength_correct; lia). apply nth_indep. lia. }
  unfold start_of, steps_of, walk_of_key_pair, steps_left. cbn [walk_starts walk_steps].
  rewrite Znth_map by (unfold bytes_of; rewrite Zlength_map, Zlength_correct; lia).
  rewrite byte_is, Byte.unsigned_repr by rep_lia. rewrite Byte.unsigned_repr by rep_lia. lia.
Qed.

Lemma chains_of_key_pair : forall layer tree_address keypair_index indexes key starts steps,
  key_pair_indexes indexes ->
  chain_count (walk_of_key_pair layer tree_address keypair_index indexes key starts steps) = 35.
Proof.
  intros layer tree_address keypair_index indexes key starts steps low.
  unfold chain_count, walk_of_key_pair, bytes_of. cbn [walk_starts].
  rewrite Zlength_map, Zlength_correct, (proj1 low). reflexivity.
Qed.

Lemma walk_of_key_pair_is_good : forall layer tree_address keypair_index indexes key starts steps,
  key_pair_indexes indexes -> good_walk (walk_of_key_pair layer tree_address keypair_index indexes key starts steps).
Proof.
  intros layer tree_address keypair_index indexes key starts steps low.
  unfold good_walk. rewrite chains_of_key_pair by exact low.
  split3; [apply readable_share_top | apply readable_share_top |].
  split; [unfold walk_of_key_pair; cbn [walk_key]; apply pack_address_length |].
  split; [unfold walk_of_key_pair, steps_left, bytes_of; cbn [walk_steps];
    rewrite !Zlength_map, Zlength_correct, (proj1 low); reflexivity |].
  split; [lia |]. split; [cbn [walk_of_key_pair walk_chains_per_key]; lia |].
  intros chain inside.
  destruct (start_of_key_pair layer tree_address keypair_index indexes key starts steps chain low inside)
    as (start & left & low_index).
  lia.
Qed.

(* The values the chains reach are those of the BIP, and so is their hash. *)
Lemma key_pair_walked : forall layer tree_address keypair_index indexes key starts steps pk_seed chain_values,
  key_pair_indexes indexes -> Zlength chain_values = 560 ->
  byte_values (concat (values_walked pk_seed (walk_of_key_pair layer tree_address keypair_index indexes key starts steps)
    (value_pieces 35 chain_values)))
  = concat (map (fun chain => wots_tw_chain_iter (value_at (byte_values chain_values) chain) (nth chain indexes 0%nat)
      chain_last_index (byte_values pk_seed) layer tree_address keypair_index chain) (seq 0 35)).
Proof.
  intros layer tree_address keypair_index indexes key starts steps pk_seed chain_values good whole.
  rewrite byte_values_concat. f_equal. unfold values_walked. rewrite chains_of_key_pair by exact good.
  unfold upto. change (Z.to_nat 35) with 35%nat. rewrite !map_map. apply map_ext_in. intros chain member.
  apply in_seq in member.
  destruct (start_of_key_pair layer tree_address keypair_index indexes key starts steps (Z.of_nat chain) good ltac:(lia))
    as (start & left & low).
  unfold value_after. rewrite start, left.
  change (walk_key (walk_of_key_pair layer tree_address keypair_index indexes key starts steps))
    with (bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0)).
  rewrite walked_in_tree by lia. rewrite !Nat2Z.id in *.
  replace (nth chain indexes 0 + Z.to_nat (15 - Z.of_nat (nth chain indexes 0)))%nat with chain_last_index
    by (unfold chain_last_index; lia).
  f_equal. unfold value_pieces. rewrite Znth_map by (rewrite upto_length; lia). rewrite Znth_upto by lia.
  unfold value_at, slice, sublist. rewrite byte_values_skipn, byte_values_firstn, skipn_firstn_comm.
  f_equal; [lia |]. f_equal. lia.
Qed.

Lemma stored_low_indexes : forall indexes, key_pair_indexes indexes -> stored indexes = map Vubyte (bytes_of indexes).
Proof.
  intros indexes [_ low]. unfold stored, bytes_of. rewrite map_map. apply map_ext_in. intros index member.
  rewrite Forall_forall in low. specialize (low index member). unfold Vubyte. rewrite Byte.unsigned_repr by rep_lia.
  reflexivity.
Qed.

(* ---- The public key ---- *)

Lemma body_wots_tw_public_key_in_tree : semax_body Vprog wots_tw_counts_on f_shrincs_wots_tw_public_key_in_tree
  wots_tw_public_key_in_tree_spec.
Proof.
  start_function. rename H into values_length, H0 into message_length, H1 into layer_range, H2 into tree_range,
    H3 into keypair_range.
  change (2 ^ 32) with 4294967296 in keypair_range.
  rewrite (bytes_of_length message_share message 16 message_pointer message_length).
  forward_call (v_start_indexes, message_pointer, Tsh, message_share, message).
  rewrite <- (bytes_of_length message_share message 16 message_pointer message_length).
  pose proof (message_indexes_are_low (byte_values message)) as low.
  remember (wots_tw_message_to_indexes (byte_values message)) as indexes eqn: indexes_are.
  rewrite stored_low_indexes by exact low.
  assert (starts_length : Zlength (bytes_of indexes) = 35)
    by (unfold bytes_of; rewrite Zlength_map, Zlength_correct, (proj1 low); reflexivity).
  rewrite <- (bytes_of_length Tsh (bytes_of indexes) 35 v_start_indexes starts_length).
  forward_call (v_step_counts, v_start_indexes, Tsh, Tsh, bytes_of indexes, 15).
  { rewrite starts_length. entailer!. }
  { rewrite starts_length. cancel. }
  { unfold bytes_of. apply Forall_map, Forall_forall. intros index_value member.
    destruct low as [_ low]. rewrite Forall_forall in low. specialize (low index_value member).
    change (Byte.unsigned (Byte.repr (Z.of_nat index_value)) <= 15).
    rewrite Byte.unsigned_repr by rep_lia. lia. }
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_key_address) with (data_at_ Tsh t_address v_key_address).
  forward_call (v_key_address, tree, Tsh, tree_share, layer, tree_address, Int.repr keypair_index, Int.repr 0).
  change (Int.unsigned (Int.repr 0)) with 0. rewrite (Int.unsigned_repr keypair_index) by rep_lia.
  forward. forward. forward. forward. forward. forward.
  set (walk := walk_of_key_pair layer tree_address keypair_index indexes v_key_address v_start_indexes v_step_counts).
  pose proof (walk_of_key_pair_is_good layer tree_address keypair_index indexes v_key_address v_start_indexes v_step_counts
    low) as good. fold walk in good.
  pose proof (chains_of_key_pair layer tree_address keypair_index indexes v_key_address v_start_indexes v_step_counts low)
    as chains. fold walk in chains.
  assert (walk_there : data_at Tsh (Tstruct _shrincs_chain_walk noattr)
        (v_key_address, (Vlong (Int64.repr (Int.unsigned (Int.repr 35))), (v_start_indexes, (v_step_counts,
          (Vlong (Int64.repr (Int.unsigned (Int.repr 35))), Vint (Int.repr 0)))))) v_walk
      * bytes_at Tsh (bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0)) v_key_address
      * bytes_at Tsh (bytes_of indexes) v_start_indexes
      * bytes_at Tsh (steps_left 15 (bytes_of indexes)) v_step_counts
      |-- walk_at walk v_walk).
  { unfold walk_at. rewrite chains. change (Int.unsigned (Int.repr 35)) with 35. unfold walk, walk_of_key_pair.
    cbn [walk_struct_share walk_bytes_share walk_key walk_starts walk_steps walk_chains_per_key walk_key_pointer
         walk_starts_pointer walk_steps_pointer]. cancel. }
  sep_apply walk_there. clear walk_there.
  (* The values of the signature, copied: the walk writes over them. *)
  assert_PROP (field_compatible (tarray t_hash_value 35) [] v_chain_tips) as tips_fit by entailer!.
  change (data_at_ Tsh (tarray (Tstruct _shrincs_hash_value noattr) 35) v_chain_tips)
    with (data_at_ Tsh (tarray t_hash_value 35) v_chain_tips).
  rewrite (cells_of_an_object Tsh (tarray t_hash_value 35) 560) by (reflexivity || lia || assumption).
  forward_call (v_chain_tips, values_pointer, Tsh, values_share, chain_values).
  { rewrite values_length. entailer!. }
  { rewrite values_length. cancel. }
  set (values := value_pieces 35 chain_values).
  assert (values_good : good_values walk values).
  { split; [rewrite chains; apply value_pieces_length; lia | apply value_pieces_whole; [lia | exact values_length]]. }
  replace (bytes_at Tsh chain_values v_chain_tips) with (bytes_at Tsh (concat values) v_chain_tips)
    by (unfold values; rewrite value_pieces_joined by (lia || exact values_length); reflexivity).
  forward_call (hashes, v_walk, v_chain_tips, hashes_share, Tsh, pk_seed, walk, values, gv).
  set (tips := concat (values_walked pk_seed walk values)).
  assert (tips_length : Zlength tips = 560).
  { unfold tips. rewrite (concat_of_same_size _ 16 (values_walked_whole pk_seed walk values values_good)).
    unfold values_walked. rewrite Zlength_map, upto_length, chains by lia. reflexivity. }
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_public_key_address)
    with (data_at_ Tsh t_address v_public_key_address).
  forward_call (v_public_key_address, tree, Tsh, tree_share, layer, tree_address, Int.repr keypair_index).
  rewrite (Int.unsigned_repr keypair_index) by rep_lia.
  set (key_address := bytes_of (wots_tw_public_key_address layer tree_address keypair_index)).
  assert (key_address_length : Zlength key_address = 22) by apply pack_address_length.
  rewrite <- (part_with_bytes Tsh tips v_chain_tips) by lia.
  forward_call (hashes, public_key, v_public_key_address, v_chain_tips, hashes_share, key_share, Tsh, Tsh, pk_seed,
    key_address, tips, gv).
  { rewrite tips_length. entailer!. simpl. rewrite isptr_offset_val_zero by exact (proj1 tips_fit). reflexivity. }
  rewrite (part_with_bytes Tsh tips v_chain_tips) by lia.
  assert (key_reached : tweakable_hash_bytes pk_seed key_address tips
      = wots_tw_key pk_seed chain_values message layer tree_address keypair_index).
  { unfold tweakable_hash_bytes, tips, walk, values. rewrite key_pair_walked by assumption. unfold key_address.
    unfold wots_tw_public_key_address. rewrite byte_values_of_an_address, indexes_are. reflexivity. }
  rewrite key_reached.
  (* The stack is given back. *)
  sep_apply (address_forgotten key_address v_public_key_address key_address_length).
  sep_apply (bytes_to_overwrite Tsh tips 560 v_chain_tips tips_length).
  rewrite <- (cells_of_an_object Tsh (tarray t_hash_value 35) 560) by (reflexivity || lia || assumption).
  unfold walk_at. rewrite chains. unfold walk, walk_of_key_pair.
  cbn [walk_struct_share walk_bytes_share walk_key walk_starts walk_steps walk_chains_per_key walk_key_pointer
       walk_starts_pointer walk_steps_pointer]. Intros.
  sep_apply (address_forgotten (bytes_of (wots_tw_hash_address layer tree_address keypair_index 0 0)) v_key_address
    ltac:(apply pack_address_length)).
  sep_apply (bytes_to_overwrite Tsh (bytes_of indexes) 35 v_start_indexes starts_length).
  sep_apply (bytes_to_overwrite Tsh (steps_left 15 (bytes_of indexes)) 35 v_step_counts
    ltac:(rewrite steps_left_length; exact starts_length)).
  sep_apply (data_at_data_at_ Tsh t_chain_walk (v_key_address, (Vlong (Int64.repr 35), (v_start_indexes, (v_step_counts,
    (Vlong (Int64.repr 35), Vint (Int.repr 0))))))).
  clear - SH. entailer!.
Qed.
