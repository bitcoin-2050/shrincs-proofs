(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the C library computes on the path with state, in bytes, against what the specification says, in numbers:
   the chains, the public key of a leaf, the climb of the tree. No program here. *)

Require Import VST.floyd.proofauto.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful Bytes ProgramSha256 ProgramStream ProgramTweakable ChainOrder ProgramChains
  ProgramWotsC ProgramTrees HashFacts BigEndian VerifDigest VerifAddresses VerifTweakable VerifMessageDigest VerifChains.
Local Open Scope Z_scope.

(* ---- Bytes and numbers ---- *)

Lemma bytes_of_byte_values : forall bytes, bytes_of (byte_values bytes) = bytes.
Proof.
  intros. unfold bytes_of, byte_values. rewrite map_map. rewrite <- (map_id bytes) at 2. apply map_ext. intros byte.
  rewrite Z2Nat.id by rep_lia. apply Byte.repr_unsigned.
Qed.

Lemma byte_values_firstn : forall count bytes, byte_values (firstn count bytes) = firstn count (byte_values bytes).
Proof. intros. unfold byte_values. rewrite firstn_map. reflexivity. Qed.

Lemma byte_values_skipn : forall count bytes, byte_values (skipn count bytes) = skipn count (byte_values bytes).
Proof. intros. unfold byte_values. rewrite skipn_map. reflexivity. Qed.

Lemma byte_values_concat : forall pieces, byte_values (concat pieces) = concat (map byte_values pieces).
Proof. intros. unfold byte_values. apply concat_map. Qed.

(* A hash of the BIP is cut from a digest: its numbers are bytes. *)
Lemma byte_values_of_a_cut_digest : forall message, byte_values (bytes_of (firstn 16 (sha256 (byte_values message))))
  = firstn 16 (sha256 (byte_values message)).
Proof.
  intros. rewrite <- byte_values_of_digest, <- byte_values_firstn, bytes_of_byte_values. reflexivity.
Qed.

Lemma zeros_are_bytes : forall count, zeros count = byte_values (repeat Byte.zero count).
Proof. intros. unfold zeros, byte_values. rewrite map_repeat. reflexivity. Qed.

Lemma byte_values_of_tweakable_hash : forall pk_seed address input,
  byte_values (tweakable_hash_bytes pk_seed address input)
  = tweakable_hash (byte_values pk_seed) (byte_values address) (byte_values input).
Proof.
  intros. unfold tweakable_hash_bytes, tweakable_hash. rewrite zeros_are_bytes, <- !byte_values_app.
  apply byte_values_of_a_cut_digest.
Qed.

Lemma byte_values_of_grind_hash : forall pk_seed address digest counter,
  byte_values (grind_hash_bytes pk_seed address digest counter)
  = grind_hash (byte_values pk_seed) (byte_values address) (byte_values digest) counter.
Proof.
  intros. unfold grind_hash_bytes, grind_hash.
  rewrite !zeros_are_bytes, <- byte_values_firstn, <- (byte_values_of_big_endian 2 counter), <- !byte_values_app.
  apply byte_values_of_a_cut_digest.
Qed.

Lemma byte_values_of_an_address : forall height index address_type word1 word2 word3,
  byte_values (bytes_of (pack_address height index address_type word1 word2 word3))
  = pack_address height index address_type word1 word2 word3.
Proof.
  intros. unfold pack_address. rewrite !bytes_of_app, !byte_values_app, !byte_values_of_big_endian. reflexivity.
Qed.

(* An address of the stack, once it has served. *)
Lemma address_forgotten : forall address pointer, Zlength address = 22 ->
  bytes_at Tsh address pointer |-- data_at_ Tsh t_address pointer.
Proof.
  intros address pointer whole. rewrite address_cells. apply bytes_to_overwrite. exact whole.
Qed.

(* ---- One chain ---- *)

Lemma step_address_of_the_bip : forall height index chain step,
  byte_values (step_address (bytes_of (wots_c_hash_address height index 0 0)) chain step)
  = wots_c_hash_address height index chain step.
Proof.
  intros. unfold step_address, wots_c_hash_address, pack_address.
  assert (front : sublist 0 14 (bytes_of (big_endian 1 height ++ big_endian 8 index ++ big_endian 1 16 ++ big_endian 4 0
        ++ big_endian 4 0 ++ big_endian 4 0))
      = bytes_of (big_endian 1 height ++ big_endian 8 index ++ big_endian 1 16 ++ big_endian 4 0)).
  { rewrite !bytes_of_app. rewrite !app_assoc. rewrite <- app_assoc.
    rewrite sublist_app1 by (rewrite ?Zlength_app, ?big_endian_length; lia).
    apply sublist_same; [reflexivity |]. rewrite !Zlength_app, !big_endian_length. reflexivity. }
  rewrite front, !bytes_of_app, !byte_values_app, !byte_values_of_big_endian, <- !app_assoc. reflexivity.
Qed.

Lemma walked_of_the_bip : forall pk_seed height index chain start value count, 0 <= chain -> 0 <= start ->
  byte_values (walked pk_seed (bytes_of (wots_c_hash_address height index 0 0)) chain start value count)
  = wots_c_chain_iter (byte_values value) (Z.to_nat start) (Z.to_nat start + count) (byte_values pk_seed) height index
      (Z.to_nat chain).
Proof.
  intros pk_seed height index chain start value count chain_low start_low. unfold wots_c_chain_iter.
  replace (Z.to_nat start + count - Z.to_nat start)%nat with count by lia.
  induction count as [| count induction_hypothesis]; [reflexivity |].
  cbn [walked]. rewrite byte_values_of_tweakable_hash, step_address_of_the_bip, induction_hypothesis.
  rewrite seq_S, fold_left_app. cbn [fold_left]. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. reflexivity.
Qed.

(* ---- The public key of a leaf ---- *)

(* The value of each chain, cut from those of a signature. *)
Definition value_pieces (count : Z) (chain_values : list byte) : list (list byte) :=
  map (fun chain => sublist (16 * chain) (16 * chain + 16) chain_values) (upto count).

Lemma value_pieces_joined : forall count chain_values, 0 <= count -> Zlength chain_values = 16 * count ->
  concat (value_pieces count chain_values) = chain_values.
Proof.
  intros count chain_values nonnegative whole.
  assert (joined : forall fewer : nat, Z.of_nat fewer <= count ->
      concat (value_pieces (Z.of_nat fewer) chain_values) = sublist 0 (16 * Z.of_nat fewer) chain_values).
  { induction fewer as [| fewer induction_hypothesis]; intros enough; [reflexivity |].
    rewrite Nat2Z.inj_succ in *. unfold Z.succ in *. unfold value_pieces in *. rewrite upto_next, map_app, concat_app by lia.
    rewrite induction_hypothesis by lia. cbn [map concat]. rewrite app_nil_r.
    rewrite (sublist_split 0 (16 * Z.of_nat fewer) (16 * (Z.of_nat fewer + 1))) by lia. do 2 f_equal. lia. }
  rewrite <- (Z2Nat.id count) by lia. rewrite joined by lia. apply sublist_same; lia.
Qed.

Lemma value_pieces_length : forall count chain_values, 0 <= count -> Zlength (value_pieces count chain_values) = count.
Proof. intros. unfold value_pieces. rewrite Zlength_map. apply upto_length. assumption. Qed.

Lemma value_pieces_whole : forall count chain_values, 0 <= count -> Zlength chain_values = 16 * count ->
  Forall (fun value => Zlength value = 16) (value_pieces count chain_values).
Proof.
  intros count chain_values nonnegative whole. unfold value_pieces. apply Forall_map, Forall_forall. intros chain member.
  apply in_upto in member. change (Zlength (sublist (16 * chain) (16 * chain + 16) chain_values) = 16).
  rewrite Zlength_sublist by lia. lia.
Qed.

(* The walk of the 32 chains of a leaf, from the indexes of its signature to the last one. *)
Definition walk_of_leaf (height index : Z) (indexes : list nat) (key starts steps : val) : key_walk := {|
  walk_key := bytes_of (wots_c_hash_address height index 0 0);
  walk_starts := bytes_of indexes;
  walk_steps := steps_left 15 (bytes_of indexes);
  walk_chains_per_key := 32;
  walk_key_pointer := key;
  walk_starts_pointer := starts;
  walk_steps_pointer := steps;
  walk_struct_share := Tsh;
  walk_bytes_share := Tsh |}.

Definition chain_indexes (indexes : list nat) : Prop :=
  length indexes = 32%nat /\ Forall (fun index => index < 16)%nat indexes.

Lemma start_of_leaf : forall height index indexes key starts steps chain, chain_indexes indexes -> 0 <= chain < 32 ->
  start_of (walk_of_leaf height index indexes key starts steps) chain = Z.of_nat (nth (Z.to_nat chain) indexes 0%nat) /\
  steps_of (walk_of_leaf height index indexes key starts steps) chain
  = 15 - Z.of_nat (nth (Z.to_nat chain) indexes 0%nat) /\ (nth (Z.to_nat chain) indexes 0 < 16)%nat.
Proof.
  intros height index indexes key starts steps chain [count low] inside.
  assert (small : (nth (Z.to_nat chain) indexes 0 < 16)%nat)
    by (rewrite Forall_nth in low; apply low; lia).
  assert (byte_is : Znth chain (bytes_of indexes) = Byte.repr (Z.of_nat (nth (Z.to_nat chain) indexes 0%nat))).
  { unfold bytes_of. rewrite Znth_map by (rewrite Zlength_correct; lia). f_equal. f_equal.
    rewrite <- nth_Znth by (rewrite Zlength_correct; lia). apply nth_indep. lia. }
  unfold start_of, steps_of, walk_of_leaf, steps_left. cbn [walk_starts walk_steps].
  rewrite Znth_map by (unfold bytes_of; rewrite Zlength_map, Zlength_correct; lia).
  rewrite byte_is, Byte.unsigned_repr by rep_lia. rewrite Byte.unsigned_repr by rep_lia. lia.
Qed.

Lemma walk_of_leaf_is_good : forall height index indexes key starts steps, chain_indexes indexes ->
  good_walk (walk_of_leaf height index indexes key starts steps).
Proof.
  intros height index indexes key starts steps good. pose proof good as [count low].
  assert (chains : chain_count (walk_of_leaf height index indexes key starts steps) = 32).
  { unfold chain_count, walk_of_leaf, bytes_of. cbn [walk_starts]. rewrite Zlength_map, Zlength_correct, count. reflexivity. }
  unfold good_walk. rewrite chains.
  split3; [apply readable_share_top | apply readable_share_top |].
  split; [unfold walk_of_leaf; cbn [walk_key]; apply pack_address_length |].
  split; [unfold walk_of_leaf, steps_left, bytes_of; cbn [walk_steps]; rewrite !Zlength_map, Zlength_correct, count;
    reflexivity |].
  split; [lia |]. split; [cbn [walk_of_leaf walk_chains_per_key]; lia |].
  intros chain inside. destruct (start_of_leaf height index indexes key starts steps chain good inside) as (start & left & low_index).
  lia.
Qed.

Lemma wots_c_signature_after_the_counter : forall counter chain_values first last, (2 <= first)%nat ->
  slice (wots_c_signature counter chain_values) first last = slice (byte_values chain_values) (first - 2) (last - 2).
Proof.
  intros counter chain_values first last after. unfold slice, wots_c_signature.
  assert (two_bytes : length (big_endian 2 counter) = 2%nat) by reflexivity.
  rewrite skipn_app, two_bytes, skipn_all2 by lia. cbn [app]. f_equal. lia.
Qed.

Lemma counter_of_wots_c_signature : forall counter chain_values, 0 <= counter < 2 ^ 16 ->
  from_bytes (slice (wots_c_signature counter chain_values) 0 2) = counter.
Proof.
  intros counter chain_values counter_range. change (2 ^ 16) with 65536 in counter_range.
  assert (two_bytes : slice (wots_c_signature counter chain_values) 0 2
      = [Z.to_nat (counter / 256 mod 256); Z.to_nat (counter / 1 mod 256)]) by reflexivity.
  rewrite two_bytes. unfold from_bytes. cbn [fold_left].
  pose proof (Z.mod_pos_bound (counter / 256) 256 ltac:(lia)). pose proof (Z.mod_pos_bound (counter / 1) 256 ltac:(lia)).
  rewrite !Z2Nat.id by lia. rewrite Z.div_1_r.
  rewrite (Z.mod_small (counter / 256)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z.div_mod counter 256 ltac:(lia)). lia.
Qed.

(* The values the chains of a leaf reach. *)
Definition chain_tips (pk_seed : list byte) (height index : Z) (indexes : list nat) (chain_values : list byte)
    : list (list nat) :=
  map (fun chain => wots_c_chain_iter (byte_values (sublist (16 * Z.of_nat chain) (16 * Z.of_nat chain + 16) chain_values))
    (nth chain indexes 0%nat) chain_last_index (byte_values pk_seed) height index chain) (seq 0 wots_c_chains).

Lemma leaf_walked : forall pk_seed height index indexes key starts steps chain_values, chain_indexes indexes ->
  Zlength chain_values = 512 ->
  byte_values (concat (values_walked pk_seed (walk_of_leaf height index indexes key starts steps)
    (value_pieces 32 chain_values)))
  = concat (chain_tips pk_seed height index indexes chain_values).
Proof.
  intros pk_seed height index indexes key starts steps chain_values good whole.
  rewrite byte_values_concat. f_equal. unfold values_walked, chain_tips.
  replace (chain_count (walk_of_leaf height index indexes key starts steps)) with 32
    by (unfold chain_count, walk_of_leaf, bytes_of; cbn [walk_starts]; rewrite Zlength_map, Zlength_correct, (proj1 good);
        reflexivity).
  unfold upto. change (Z.to_nat 32) with wots_c_chains. rewrite !map_map. apply map_ext_in. intros chain member.
  apply in_seq in member. unfold wots_c_chains in member.
  destruct (start_of_leaf height index indexes key starts steps (Z.of_nat chain) good ltac:(lia)) as (start & left & low).
  unfold value_after. rewrite start, left. change (walk_key (walk_of_leaf height index indexes key starts steps))
    with (bytes_of (wots_c_hash_address height index 0 0)).
  rewrite walked_of_the_bip by lia. rewrite !Nat2Z.id in *.
  replace (nth chain indexes 0 + Z.to_nat (15 - Z.of_nat (nth chain indexes 0)))%nat with chain_last_index
    by (unfold chain_last_index; lia).
  do 2 f_equal. unfold value_pieces. rewrite Znth_map by (rewrite upto_length; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

(* The public key of the BIP: from the grinding hash to the hash of the tips. *)
Lemma wots_c_key_of_the_bip : forall pk_seed counter chain_values digest height index, 0 <= counter < 2 ^ 16 ->
  wots_c_key pk_seed counter chain_values digest height index
  = Datatypes.option_map (fun indexes => tweakable_hash (byte_values pk_seed) (wots_c_public_key_address height index)
        (concat (chain_tips pk_seed height index indexes chain_values)))
      (wots_c_constant_sum_indexes
        (byte_values (grind_hash_bytes pk_seed (bytes_of (wots_c_grind_address height index)) digest counter))).
Proof.
  intros pk_seed counter chain_values digest height index counter_range.
  unfold wots_c_key, wots_c_public_key_from_signature, wots_c_map_digest.
  rewrite counter_of_wots_c_signature by exact counter_range. rewrite byte_values_of_grind_hash.
  unfold wots_c_grind_address at 2. rewrite byte_values_of_an_address. fold (wots_c_grind_address height index).
  destruct (wots_c_constant_sum_indexes _) as [indexes |]; [| reflexivity]. cbn [Datatypes.option_map]. do 3 f_equal.
  unfold chain_tips. apply map_ext_in. intros chain member. f_equal.
  rewrite wots_c_signature_after_the_counter by lia. unfold slice, sublist.
  rewrite byte_values_skipn, byte_values_firstn, skipn_firstn_comm. f_equal; [lia |]. f_equal. lia.
Qed.
