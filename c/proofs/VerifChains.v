(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The chains of a key (src/chains.h): the sort, one step of all the chains that walk, and the values given back. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ChainOrder ProgramChains HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses
  VerifBlocks VerifTweakable.
Local Open Scope Z_scope.

Lemma body_chain_address : semax_body Vprog Gprog f_shrincs_chain_address chain_address_spec.
Proof.
  start_function. rename H into good, H0 into inside.
  destruct good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  change (2 ^ 32) with 4294967296 in in_one_key.
  unfold walk_at. Intros.
  assert (some_key : Int64.repr (walk_chains_per_key walk) <> Int64.zero).
  { intros zero. apply (f_equal Int64.unsigned) in zero. rewrite Int64.unsigned_repr in zero by rep_lia.
    change (Int64.unsigned Int64.zero) with 0 in zero. lia. }
  assert (first_key : Int64.divu (Int64.repr position) (Int64.repr (walk_chains_per_key walk)) = Int64.repr 0).
  { unfold Int64.divu. rewrite !Int64.unsigned_repr by rep_lia. rewrite Z.div_small by lia. reflexivity. }
  assert (same_chain : Int64.modu (Int64.repr position) (Int64.repr (walk_chains_per_key walk)) = Int64.repr position).
  { unfold Int64.modu. rewrite !Int64.unsigned_repr by rep_lia. rewrite Z.mod_small by lia. reflexivity. }
  assert_PROP (isptr address /\ isptr (walk_key_pointer walk)) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [address_somewhere key_somewhere].
  forward. forward. forward. forward. forward.
  rewrite first_key, same_chain.
  change (data_at_ address_share t_address address) with (data_at address_share t_address (Zrepeat Vundef 22) address).
  rewrite address_is_its_bytes.
  forward_call (address, walk_key_pointer walk, address_share, walk_bytes_share walk, walk_key walk).
  { arguments_of_a_copy key_length. }
  { rewrite key_length. change (data_at_ address_share (tarray tuchar 22) address)
      with (data_at address_share (tarray tuchar 22) (Zrepeat Vundef 22) address). cancel. }
  set (chain_bytes := bytes_of (big_endian 4 position)).
  assert (chain_bytes_length : Zlength chain_bytes = 4) by (apply (big_endian_length 4)).
  sep_apply (piece_aside address_share (walk_key walk) 14 chain_bytes address ltac:(lia) ltac:(lia)).
  rewrite chain_bytes_length. Intros.
  assert (position_word : Int.unsigned (Int.repr position) = position) by (apply Int.unsigned_repr; rep_lia).
  forward_call (offset_val 14 address, address_share, Int.repr position).
  { entailer!. simpl. rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia. reflexivity. }
  rewrite position_word. fold chain_bytes.
  sep_apply (piece_written address_share (walk_key walk) 14 chain_bytes address).
  unfold with_piece. rewrite chain_bytes_length, key_length. unfold walk_at.
  entailer!. apply derives_refl.
Qed.

(* ---- Lists of pieces of one size ---- *)

Lemma concat_of_same_size : forall (pieces : list (list byte)) size, Forall (fun piece => Zlength piece = size) pieces ->
  Zlength (concat pieces) = size * Zlength pieces.
Proof.
  intros pieces size same. induction same as [| piece others piece_length _ induction_hypothesis]; [rewrite Z.mul_0_r; reflexivity |].
  cbn [concat]. rewrite Zlength_app, Zlength_cons, induction_hypothesis, piece_length. lia.
Qed.

Lemma pieces_cut : forall (pieces : list (list byte)) index, 0 <= index < Zlength pieces ->
  concat pieces = concat (sublist 0 index pieces) ++ Znth index pieces
    ++ concat (sublist (index + 1) (Zlength pieces) pieces).
Proof.
  intros pieces index inside.
  rewrite <- (sublist_same 0 (Zlength pieces) pieces) at 1 by reflexivity.
  rewrite (sublist_split 0 index), (sublist_split index (index + 1)), (sublist_len_1 index) by lia.
  rewrite !concat_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma around_an_update : forall (element : Type) (default : Inhabitant element) (elements : list element) index given,
  0 <= index < Zlength elements ->
  sublist 0 index (upd_Znth index elements given) = sublist 0 index elements /\
  sublist (index + 1) (Zlength elements) (upd_Znth index elements given)
  = sublist (index + 1) (Zlength elements) elements.
Proof. intros. split; list_solve. Qed.

(* One piece, to be read, and what the pieces become once another takes its place. *)
Lemma piece_of_pieces_aside : forall memory_share (pieces : list (list byte)) size index given pointer,
  Forall (fun piece => Zlength piece = size) pieces -> 0 <= index < Zlength pieces -> Zlength given = size ->
  bytes_at memory_share (concat pieces) pointer
  |-- bytes_at memory_share (Znth index pieces) (offset_val (size * index) pointer)
      * (bytes_at memory_share given (offset_val (size * index) pointer)
         -* bytes_at memory_share (concat (upd_Znth index pieces given)) pointer).
Proof.
  intros memory_share pieces size index given pointer same inside given_length.
  assert (before_length : Zlength (concat (sublist 0 index pieces)) = size * index).
  { rewrite (concat_of_same_size _ size) by (apply Forall_sublist; exact same). rewrite Zlength_sublist by lia. lia. }
  assert (piece_length : Zlength (Znth index pieces) = size)
    by (rewrite Forall_Znth in same; apply same, inside).
  assert (changed_length : Zlength (upd_Znth index pieces given) = Zlength pieces) by (apply upd_Znth_Zlength; lia).
  rewrite (pieces_cut pieces index inside), (pieces_cut (upd_Znth index pieces given) index) by lia.
  destruct (around_an_update _ _ pieces index given inside) as (front_same & back_same).
  rewrite changed_length, upd_Znth_same, front_same, back_same by lia.
  rewrite !bytes_at_app, before_length, piece_length, given_length.
  cancel. apply -> wand_sepcon_adjoint. cancel.
Qed.

(* ---- One chain put in its place ---- *)

Lemma step_address_length : forall key_address chain step, Zlength key_address = 22 ->
  Zlength (step_address key_address chain step) = 22.
Proof.
  intros. unfold step_address. rewrite !Zlength_app, Zlength_sublist, !big_endian_length by lia. reflexivity.
Qed.

Lemma tweakable_hash_length : forall pk_seed address input, Zlength (tweakable_hash_bytes pk_seed address input) = 16.
Proof.
  intros. unfold tweakable_hash_bytes, tweakable_hash, bytes_of.
  pose proof (sha256_length (pk_seed ++ Zrepeat Byte.zero 48 ++ address ++ input)) as whole.
  unfold sha256_bytes, bytes_of in whole. rewrite !byte_values_app in whole.
  change (byte_values (Zrepeat Byte.zero 48)) with (zeros 48) in whole.
  rewrite Zlength_correct, length_map in *. rewrite length_firstn. lia.
Qed.

Lemma walked_length : forall pk_seed key_address chain start value count, Zlength value = 16 ->
  Zlength (walked pk_seed key_address chain start value count) = 16.
Proof.
  intros pk_seed key_address chain start value count value_length. destruct count; [exact value_length |].
  apply tweakable_hash_length.
Qed.

Lemma block_of_length : forall pk_seed walk values chain count, good_walk walk -> good_values walk values ->
  0 <= chain < chain_count walk -> Zlength (block_of pk_seed walk values chain count) = 64.
Proof.
  intros pk_seed walk values chain count good values_good inside.
  destruct good as (_ & _ & key_length & _). destruct values_good as [value_count value_lengths].
  rewrite Forall_Znth in value_lengths.
  unfold block_of, value_after. apply padded_tail_length.
  rewrite Zlength_app, step_address_length, walked_length by (try assumption; apply value_lengths; lia). lia.
Qed.

Lemma sorted_blocks : forall pk_seed walk values order made, good_walk walk -> good_values walk values ->
  Forall (fun chain => 0 <= chain < chain_count walk) order ->
  Forall (fun block => Zlength block = 64) (map (fun chain => block_of pk_seed walk values chain (made chain)) order).
Proof.
  intros pk_seed walk values order made good values_good order_inside. apply Forall_map.
  eapply Forall_impl; [| exact order_inside]. intros chain inside. apply block_of_length; assumption.
Qed.

Lemma stored_at_the_end : forall bytes new, Zlength bytes < 140 ->
  upd_Znth (Zlength bytes) (filled bytes) (Vubyte new) = filled (bytes ++ [new]).
Proof.
  intros bytes new room. pose proof (Zlength_nonneg bytes). unfold filled.
  rewrite map_app, Zlength_app. change (Zlength [new]) with 1. list_solve.
Qed.

Lemma address_cells : forall address_share pointer,
  data_at_ address_share t_address pointer = data_at_ address_share (tarray tuchar 22) pointer.
Proof. intros. apply address_is_its_bytes. Qed.

Lemma blocks_place : forall sorted, field_compatible t_sorted_chains [] sorted -> blocks_of sorted = offset_val 0 sorted.
Proof. intros. unfold blocks_of. rewrite field_address_offset by auto with field_compatible. reflexivity. Qed.

(* The walk in memory, put together again. *)
Lemma walk_closed : forall walk pointer,
  data_at (walk_struct_share walk) t_chain_walk
     (walk_key_pointer walk, (Vlong (Int64.repr (walk_chains_per_key walk)), (walk_starts_pointer walk,
       (walk_steps_pointer walk, (Vlong (Int64.repr (chain_count walk)), Vint (Int.repr 0)))))) pointer
  * bytes_at (walk_bytes_share walk) (walk_key walk) (walk_key_pointer walk)
  * data_at (walk_bytes_share walk) (tarray tuchar (chain_count walk)) (map Vubyte (walk_starts walk))
      (walk_starts_pointer walk)
  * bytes_at (walk_bytes_share walk) (walk_steps walk) (walk_steps_pointer walk)
  |-- walk_at walk pointer.
Proof. intros. unfold walk_at, bytes_at, chain_count. cancel. Qed.

Lemma walk_closed_after_steps : forall walk pointer, Zlength (walk_steps walk) = chain_count walk ->
  data_at (walk_struct_share walk) t_chain_walk
     (walk_key_pointer walk, (Vlong (Int64.repr (walk_chains_per_key walk)), (walk_starts_pointer walk,
       (walk_steps_pointer walk, (Vlong (Int64.repr (chain_count walk)), Vint (Int.repr 0)))))) pointer
  * bytes_at (walk_bytes_share walk) (walk_key walk) (walk_key_pointer walk)
  * bytes_at (walk_bytes_share walk) (walk_starts walk) (walk_starts_pointer walk)
  * data_at (walk_bytes_share walk) (tarray tuchar (chain_count walk)) (map Vubyte (walk_steps walk))
      (walk_steps_pointer walk)
  |-- walk_at walk pointer.
Proof. intros walk pointer steps_length. unfold walk_at, bytes_at. rewrite steps_length. cancel. Qed.

Lemma body_append_chain : semax_body Vprog Gprog f_shrincs_append_chain append_chain_spec.
Proof.
  start_function. rename H into good, H0 into values_good, H1 into inside, H2 into room.
  pose proof good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  pose proof (Zlength_nonneg order) as order_nonnegative.
  unfold sorted_at. Intros. rename H into fits, H1 into order_inside. clear H0.
  forward.
  unfold walk_at. Intros.
  rewrite (bytes_of_length (walk_bytes_share walk) (walk_starts walk) (chain_count walk)) by reflexivity.
  forward.
  forward.
  { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
  rewrite Znth_map by exact inside. set (start := Znth position (walk_starts walk)).
  forward.
  assert (start_word : Int.zero_ext 8 (Int.repr (Byte.unsigned start)) = Int.repr (Byte.unsigned start))
    by (apply zero_ext_inrange; simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia).
  unfold Vubyte at 1. rewrite ?start_word.
  sep_apply (walk_closed walk walk_pointer).
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_address) with (data_at_ Tsh t_address v_address).
  forward_call (v_address, walk_pointer, Tsh, walk, position).
  set (address := sublist 0 14 (walk_key walk) ++ bytes_of (big_endian 4 position) ++ sublist 18 22 (walk_key walk)).
  assert (address_length : Zlength address = 22).
  { unfold address. rewrite !Zlength_app, !Zlength_sublist, big_endian_length by lia. reflexivity. }
  pose proof values_good as [value_count value_lengths]. rewrite Forall_Znth in value_lengths.
  assert (value_length : Zlength (Znth position values) = 16) by (apply value_lengths; lia).
  replace (8960 - 64 * Zlength order) with (8960 - 64 * Zlength order) by reflexivity.
  rewrite (next_cells sorted_share 64 8960 (64 * Zlength order) (blocks_of sorted)) by lia. Intros.
  forward_call (offset_val (64 * Zlength order) (blocks_of sorted), v_address, value_pointer, sorted_share, Tsh, value_share,
    address, Znth position values).
  { entailer!. simpl. rewrite blocks_place, ?offset_offset_val by exact fits. reflexivity. }
  forward_call (offset_val (64 * Zlength order) (blocks_of sorted), value_pointer, sorted_share, value_share, address,
    Znth position values, Znth position values, Int.repr (Byte.unsigned start)).
  { entailer!. simpl. rewrite blocks_place, ?offset_offset_val by exact fits. reflexivity. }
  assert (block_is : padded_tail ((sublist 0 18 address ++ bytes_of (big_endian 4 (Int.unsigned (Int.repr (Byte.unsigned start)))))
        ++ Znth position values) = block_of pk_seed walk values position 0).
  { unfold block_of, value_after, step_address. cbn [walked Z.to_nat]. rewrite Z.add_0_r. f_equal. f_equal.
    rewrite Int.unsigned_repr by rep_lia. unfold start_of. fold start. rewrite app_assoc. f_equal.
    unfold address. rewrite app_assoc, sublist_app1, sublist_same
      by (rewrite ?Zlength_app, ?Zlength_sublist, ?big_endian_length by lia; lia).
    reflexivity. }
  rewrite block_is.
  forward. forward. forward.
  pose proof (sorted_blocks pk_seed walk values order (fun _ => 0) good values_good order_inside) as blocks_whole.
  pose proof (concat_of_same_size _ _ blocks_whole) as blocks_length. rewrite Zlength_map in blocks_length.
  sep_apply (bytes_joined sorted_share (concat (map (fun chain => block_of pk_seed walk values chain 0) order))
    (block_of pk_seed walk values position 0) (64 * Zlength order) (blocks_of sorted) blocks_length).
  assert (starts_stored : upd_Znth (Zlength order) (filled (map (fun chain => Znth chain (walk_starts walk)) order))
      (Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned start))))
    = filled (map (fun chain => Znth chain (walk_starts walk)) (order ++ [position]))).
  { rewrite start_word, map_app. rewrite <- (Zlength_map _ _ (fun chain => Znth chain (walk_starts walk)) order).
    apply (stored_at_the_end _ start). rewrite Zlength_map. exact room. }
  assert (positions_stored : upd_Znth (Zlength order) (filled (map Byte.repr order))
      (Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr (Int64.Z_mod_modulus position)))))
    = filled (map Byte.repr (order ++ [position]))).
  { rewrite Int64.Z_mod_modulus_eq, Z.mod_small, Int.zero_ext_idem, stored_byte, map_app by rep_lia.
    rewrite <- (Zlength_map _ _ Byte.repr order). apply (stored_at_the_end _ (Byte.repr position)).
    rewrite Zlength_map. exact room. }
  rewrite starts_stored, positions_stored.
  assert (next_count : Zlength (order ++ [position]) = Zlength order + 1)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (all_inside : Forall (fun chain => 0 <= chain < chain_count walk) (order ++ [position]))
    by (apply Forall_app; split; [exact order_inside | constructor; [exact inside | constructor]]).
  assert (blocks_joined : concat (map (fun chain => block_of pk_seed walk values chain 0) (order ++ [position]))
      = concat (map (fun chain => block_of pk_seed walk values chain 0) order) ++ block_of pk_seed walk values position 0)
    by (rewrite map_app, concat_app; cbn [map concat]; rewrite app_nil_r; reflexivity).
  unfold sorted_at. rewrite next_count, blocks_joined, add64_repr. change (Int.unsigned (Int.repr 1)) with 1.
  replace (64 * (Zlength order + 1)) with (64 * Zlength order + 64) by lia.
  sep_apply (bytes_to_overwrite Tsh address 22 v_address address_length).
  rewrite <- address_cells.
  entailer!.
Qed.

(* ---- The memory of the sorted chains, before and after ---- *)

(* The cells of any object: its bytes, not written. *)
Lemma cells_of_an_object : forall memory_share type count pointer, sizeof type = count -> 0 <= count ->
  field_compatible type [] pointer ->
  data_at_ memory_share type pointer = data_at_ memory_share (tarray tuchar count) pointer.
Proof.
  intros memory_share type count pointer size nonnegative fits.
  assert (cells_fit : field_compatible (tarray tuchar count) [] pointer).
  { destruct pointer; try (destruct fits; contradiction).
    destruct fits as (_ & _ & inside & _). unfold size_compatible in inside. rewrite size in inside.
    apply bytes_compatible; lia. }
  rewrite <- (memory_block_data_at_ memory_share type) by exact fits.
  rewrite <- (memory_block_data_at_ memory_share (tarray tuchar count)) by exact cells_fit.
  rewrite size. simpl sizeof. rewrite Z.max_r by lia. rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma cells_joined : forall memory_share first count pointer, 0 <= first <= count ->
  data_at_ memory_share (tarray tuchar first) pointer
  * data_at_ memory_share (tarray tuchar (count - first)) (offset_val first pointer)
  |-- data_at_ memory_share (tarray tuchar count) pointer.
Proof. intros. rewrite (empty_cells_cut memory_share first count) by assumption. apply derives_refl. Qed.

Definition no_chain : list (list val) * (list val * (list val * (list (list val) * (val * val)))) :=
  (Zrepeat (Zrepeat Vundef 64) 140, (Zrepeat Vundef 140, (Zrepeat Vundef 140, (Zrepeat (Zrepeat Vundef 16) 140,
    (Vlong (Int64.repr 0), Vint (Int.repr 0)))))).

Lemma nothing_sorted : forall sorted_share pk_seed walk values made sorted,
  data_at sorted_share t_sorted_chains no_chain sorted |-- sorted_at sorted_share pk_seed walk values [] made sorted.
Proof.
  intros. unfold no_chain. assert_PROP (field_compatible t_sorted_chains [] sorted) as fits by entailer!.
  unfold_data_at (data_at sorted_share t_sorted_chains _ sorted).
  rewrite (field_at_data_at _ _ (DOT _blocks)), (field_at_data_at _ _ (DOT _outputs)).
  fold (blocks_of sorted) (outputs_of sorted).
  assert_PROP (field_compatible (tarray t_block 140) [] (blocks_of sorted)
      /\ field_compatible (tarray t_hash_value 140) [] (outputs_of sorted)) as arrays_fit by entailer!.
  destruct arrays_fit as [blocks_fit outputs_fit].
  sep_apply (data_at_data_at_ sorted_share (tarray t_block 140) (Zrepeat (Zrepeat Vundef 64) 140) (blocks_of sorted)).
  sep_apply (data_at_data_at_ sorted_share (tarray t_hash_value 140) (Zrepeat (Zrepeat Vundef 16) 140)
    (outputs_of sorted)).
  rewrite (cells_of_an_object sorted_share (tarray t_block 140) 8960), (cells_of_an_object sorted_share
    (tarray t_hash_value 140) 2240) by (reflexivity || lia || assumption).
  sep_apply (nothing_written sorted_share 8960 (blocks_of sorted) ltac:(lia)).
  unfold sorted_at. cbn [map concat]. rewrite Zlength_nil, Z.mul_0_r.
  entailer!.
Qed.

Lemma sorted_forgotten : forall sorted_share pk_seed walk values order made sorted, good_walk walk ->
  good_values walk values ->
  sorted_at sorted_share pk_seed walk values order made sorted |-- data_at_ sorted_share t_sorted_chains sorted.
Proof.
  intros sorted_share pk_seed walk values order made sorted good values_good. unfold sorted_at. Intros.
  rename H into fits, H0 into order_length, H1 into order_inside.
  pose proof (sorted_blocks pk_seed walk values order made good values_good order_inside) as blocks_whole.
  pose proof (concat_of_same_size _ _ blocks_whole) as blocks_length. rewrite Zlength_map in blocks_length.
  pose proof (Zlength_nonneg order) as order_nonnegative.
  sep_apply (bytes_to_overwrite sorted_share (concat (map (fun chain => block_of pk_seed walk values chain (made chain)) order))
    (64 * Zlength order) (blocks_of sorted) blocks_length).
  sep_apply (cells_joined sorted_share (64 * Zlength order) 8960 (blocks_of sorted) ltac:(lia)).
  assert (blocks_fit : field_compatible (tarray t_block 140) [] (blocks_of sorted)).
  { unfold blocks_of. rewrite field_address_offset by auto with field_compatible.
    assert (its_type : nested_field_type t_sorted_chains (DOT _blocks) = tarray t_block 140) by reflexivity.
    rewrite <- its_type. apply field_compatible_nested_field. auto with field_compatible. }
  assert (outputs_fit : field_compatible (tarray t_hash_value 140) [] (outputs_of sorted)).
  { unfold outputs_of. rewrite field_address_offset by auto with field_compatible.
    assert (its_type : nested_field_type t_sorted_chains (DOT _outputs) = tarray t_hash_value 140) by reflexivity.
    rewrite <- its_type. apply field_compatible_nested_field. auto with field_compatible. }
  rewrite <- (cells_of_an_object sorted_share (tarray t_block 140) 8960), <- (cells_of_an_object sorted_share
    (tarray t_hash_value 140) 2240) by (reflexivity || lia || assumption).
  change (data_at_ sorted_share t_sorted_chains sorted) with (data_at sorted_share t_sorted_chains
    (Zrepeat (Zrepeat Vundef 64) 140, (Zrepeat Vundef 140, (Zrepeat Vundef 140, (Zrepeat (Zrepeat Vundef 16) 140,
      (Vundef, Vundef))))) sorted).
  unfold_data_at (data_at sorted_share t_sorted_chains _ sorted).
  rewrite (field_at_data_at _ _ (DOT _blocks)), (field_at_data_at _ _ (DOT _outputs)).
  fold (blocks_of sorted) (outputs_of sorted).
  cancel.
Qed.

(* ---- The sort ---- *)

Lemma steps_few : forall walk, good_walk walk -> forall chain, 0 <= chain < chain_count walk ->
  0 <= steps_of walk chain <= 15 /\ 0 <= start_of walk chain.
Proof.
  intros walk good chain inside. destruct good as (_ & _ & _ & _ & _ & _ & within). specialize (within chain inside).
  unfold start_of, steps_of in *. rep_lia.
Qed.

Lemma body_sort_longest_walks_first : semax_body Vprog Gprog f_shrincs_sort_longest_walks_first
  sort_longest_walks_first_spec.
Proof.
  start_function. rename H into good, H0 into values_good.
  pose proof good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  assert (few : forall chain, 0 <= chain < chain_count walk -> 0 <= steps_of walk chain <= 15)
    by (intros chain inside; apply (steps_few walk good chain inside)).
  assert_PROP (isptr values_pointer) as values_somewhere by (unfold bytes_at; entailer!).
  unfold walk_at. Intros.
  change (data_at_ sorted_share t_sorted_chains sorted) with (data_at sorted_share t_sorted_chains
    (Zrepeat (Zrepeat Vundef 64) 140, (Zrepeat Vundef 140, (Zrepeat Vundef 140, (Zrepeat (Zrepeat Vundef 16) 140,
      (Vundef, Vundef))))) sorted).
  forward. forward. forward. forward.
  sep_apply (nothing_sorted sorted_share pk_seed walk values (fun _ => 0) sorted).
  forward_for_simple_bound 16 (EX kinds : Z,
    PROP ()
    LOCAL (temp _chain_count (Vlong (Int64.repr (chain_count walk))); temp _sorted sorted; temp _walk walk_pointer;
           temp _values values_pointer)
    SEP (sorted_at sorted_share pk_seed walk values
           (longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)) (fun _ => 0) sorted;
         walk_at walk walk_pointer; bytes_at values_share (concat values) values_pointer))%assert.
  - unfold walk_at. entailer!.
  - rename i into kinds, H into kinds_range.
    forward_for_simple_bound (chain_count walk) (EX position : Z,
      PROP ()
      LOCAL (temp _fewer_steps (Vint (Int.repr kinds)); temp _chain_count (Vlong (Int64.repr (chain_count walk)));
             temp _sorted sorted; temp _walk walk_pointer; temp _values values_pointer)
      SEP (sorted_at sorted_share pk_seed walk values
             (longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)
              ++ chains_with (steps_of walk) position (15 - kinds)) (fun _ => 0) sorted;
           walk_at walk walk_pointer; bytes_at values_share (concat values) values_pointer))%assert.
    + change (chains_with (steps_of walk) 0 (15 - kinds)) with (@nil Z). rewrite app_nil_r. entailer!.
    + rename i into position, H into inside.
      unfold walk_at. Intros.
      rewrite (bytes_of_length (walk_bytes_share walk) (walk_steps walk) (chain_count walk)) by exact steps_length.
      forward. forward.
      { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
      rewrite Znth_map by lia. set (made := Znth position (walk_steps walk)).
      sep_apply (walk_closed_after_steps walk walk_pointer steps_length).
      assert (test_is : Int.repr (Byte.unsigned made) = Int.sub (Int.sub (Int.shl (Int.repr 1) (Int.repr 4)) (Int.repr 1))
          (Int.repr kinds) <-> steps_of walk position = 15 - kinds).
      { change (Int.sub (Int.shl (Int.repr 1) (Int.repr 4)) (Int.repr 1)) with (Int.repr 15). rewrite sub_repr.
        unfold steps_of. fold made. split; [| intros same; rewrite same; reflexivity].
        intros same. apply (f_equal Int.unsigned) in same. rewrite !Int.unsigned_repr in same by rep_lia. exact same. }
      assert (longer : longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)
          ++ chains_with (steps_of walk) (position + 1) (15 - kinds)
        = (longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)
             ++ chains_with (steps_of walk) position (15 - kinds))
          ++ (if steps_of walk position =? 15 - kinds then [position] else []))
        by (rewrite chains_with_next by lia; rewrite app_assoc; reflexivity).
      set (order := longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)
        ++ chains_with (steps_of walk) position (15 - kinds)) in *.
      forward_if.
      * (* This chain makes the steps of this round. *)
        apply test_is in H. rewrite (proj2 (Z.eqb_eq _ _) H) in longer.
        pose proof values_good as [value_count value_lengths].
        assert (value_length : Zlength (Znth position values) = 16)
          by (rewrite Forall_Znth in value_lengths; apply value_lengths; lia).
        assert (room : Zlength order < 140).
        { pose proof (order_has_room (chain_count walk) (steps_of walk) ltac:(lia) few (Z.to_nat kinds) position ltac:(lia)
            inside ltac:(lia)) as room. rewrite Z2Nat.id in room by lia. fold order in room. lia. }
        sep_apply (piece_of_pieces_aside values_share values 16 position (Znth position values) values_pointer value_lengths
          ltac:(lia) value_length).
        Intros.
        forward_call (sorted, walk_pointer, offset_val (16 * position) values_pointer, sorted_share, values_share, pk_seed,
          walk, values, order, position).
        sep_apply (modus_ponens_wand (bytes_at values_share (Znth position values)
          (offset_val (16 * position) values_pointer))).
        rewrite element_put_back by lia. rewrite longer. entailer!.
      * (* Another number of steps: it waits for its round. *)
        assert (other : steps_of walk position <> 15 - kinds) by (intros same; apply H, test_is, same).
        rewrite (proj2 (Z.eqb_neq _ _) other), app_nil_r in longer.
        forward. rewrite longer. entailer!.
    + assert (one_kind_more : longest_first (chain_count walk) (steps_of walk) (Z.to_nat kinds)
          ++ chains_with (steps_of walk) (chain_count walk) (15 - kinds)
        = longest_first (chain_count walk) (steps_of walk) (Z.to_nat (kinds + 1))).
      { replace (Z.to_nat (kinds + 1)) with (S (Z.to_nat kinds)) by lia. cbn [longest_first].
        rewrite Z2Nat.id by lia. reflexivity. }
      rewrite one_kind_more. entailer!.
  - change (longest_first (chain_count walk) (steps_of walk) (Z.to_nat 16)) with (order_of walk). entailer!.
Qed.

(* ---- How many chains walk at each step ---- *)

(* The counts of the chains below `chain`, with one more at the first `done` steps. *)
Definition counts_during (walk : key_walk) (chain done : Z) : list val :=
  map (fun step => Vlong (Int64.repr (walking_count (steps_of walk) chain step + (if step <? done then 1 else 0))))
    (upto 15).

Lemma counts_during_length : forall walk chain done, Zlength (counts_during walk chain done) = 15.
Proof. intros. unfold counts_during. rewrite Zlength_map. reflexivity. Qed.

Lemma Znth_counts_during : forall (default : Inhabitant val) walk chain done step, 0 <= step < 15 ->
  @Znth _ default step (counts_during walk chain done)
  = Vlong (Int64.repr (walking_count (steps_of walk) chain step + (if step <? done then 1 else 0))).
Proof.
  intros. unfold counts_during. rewrite Znth_map by exact H. rewrite Znth_upto by exact H. reflexivity.
Qed.

Lemma one_more_counted : forall walk chain done, 0 <= done < 15 ->
  upd_Znth done (counts_during walk chain done) (Vlong (Int64.repr (walking_count (steps_of walk) chain done + 1)))
  = counts_during walk chain (done + 1).
Proof.
  intros walk chain done inside. pose proof (counts_during_length walk chain done) as before_length.
  pose proof (counts_during_length walk chain (done + 1)) as after_length.
  apply Znth_eq_ext; rewrite upd_Znth_Zlength by lia; [lia |].
  intros step step_inside. rewrite before_length in step_inside. rewrite (Znth_counts_during _ walk chain (done + 1)) by lia.
  destruct (Z.eq_dec step done) as [same | other].
  - subst step. rewrite upd_Znth_same by lia. destruct (Z.ltb_spec done (done + 1)); [reflexivity | lia].
  - rewrite upd_Znth_diff by lia. rewrite Znth_counts_during by lia.
    destruct (Z.ltb_spec step done), (Z.ltb_spec step (done + 1)); reflexivity || lia.
Qed.

Lemma nothing_counted_yet : forall walk chain, counts_during walk chain 0 = walking_counts walk chain.
Proof.
  intros. apply map_ext_in. intros step inside. apply in_upto in inside.
  destruct (Z.ltb_spec step 0); [lia |]. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma chain_counted : forall walk chain, 0 <= chain ->
  counts_during walk chain (steps_of walk chain) = walking_counts walk (chain + 1).
Proof. intros. apply map_ext. intros step. rewrite walking_count_next by assumption. reflexivity. Qed.

Lemma body_count_walking_chains : semax_body Vprog Gprog f_shrincs_count_walking_chains count_walking_chains_spec.
Proof.
  start_function. rename H into good.
  pose proof good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  assert (few : forall chain, 0 <= chain < chain_count walk -> 0 <= steps_of walk chain <= 15)
    by (intros chain inside; apply (steps_few walk good chain inside)).
  forward_for_simple_bound 15 (EX step : Z,
    PROP ()
    LOCAL (temp _walking_counts counts; temp _walk walk_pointer)
    SEP (data_at counts_share (tarray tulong 15) (Zrepeat (Vlong (Int64.repr 0)) step ++ Zrepeat Vundef (15 - step)) counts;
         walk_at walk walk_pointer))%assert.
  - entailer!.
  - forward. entailer!.
    assert (one_more : upd_Znth i (Zrepeat (Vlong (Int64.repr 0)) i ++ Zrepeat Vundef (15 - i)) (Vlong (Int64.repr 0))
      = Zrepeat (Vlong (Int64.repr 0)) (i + 1) ++ Zrepeat Vundef (15 - (i + 1))) by list_solve.
    apply derives_refl'. f_equal. exact one_more.
  - change (Zrepeat (Vlong (Int64.repr 0)) 15 ++ Zrepeat Vundef (15 - 15)) with (walking_counts walk 0).
    unfold walk_at. Intros. forward.
    forward_for_simple_bound (chain_count walk) (EX chain : Z,
      PROP ()
      LOCAL (temp _chain_count (Vlong (Int64.repr (chain_count walk))); temp _walking_counts counts;
             temp _walk walk_pointer)
      SEP (data_at counts_share (tarray tulong 15) (walking_counts walk chain) counts; walk_at walk walk_pointer))%assert.
    + unfold walk_at. entailer!.
    + rename i into chain, H into inside.
      unfold walk_at. Intros.
      rewrite (bytes_of_length (walk_bytes_share walk) (walk_steps walk) (chain_count walk)) by exact steps_length.
      forward. forward.
      { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
      rewrite Znth_map by lia.
      sep_apply (walk_closed_after_steps walk walk_pointer steps_length).
      forward.
      change (Byte.unsigned (Znth chain (walk_steps walk))) with (steps_of walk chain).
      pose proof (few chain inside) as few_steps.
      rewrite Int.unsigned_repr by rep_lia. rewrite <- nothing_counted_yet.
      forward_for_simple_bound (steps_of walk chain) (EX done : Z,
        PROP ()
        LOCAL (temp _step_count (Vlong (Int64.repr (steps_of walk chain))); temp _chain (Vlong (Int64.repr chain));
               temp _chain_count (Vlong (Int64.repr (chain_count walk))); temp _walking_counts counts;
               temp _walk walk_pointer)
        SEP (data_at counts_share (tarray tulong 15) (counts_during walk chain done) counts; walk_at walk walk_pointer))%assert.
      * entailer!.
      * rename i into done, H into done_inside.
        pose proof (walking_count_bound (steps_of walk) chain done ltac:(lia)) as count_bound.
        assert (count_is : forall default : Inhabitant val, @Znth _ default done (counts_during walk chain done)
            = Vlong (Int64.repr (walking_count (steps_of walk) chain done))).
        { intros. rewrite Znth_counts_during by lia. destruct (Z.ltb_spec done done); [lia |]. rewrite Z.add_0_r. reflexivity. }
        forward.
        { entailer!. rewrite (count_is _). exact I. }
        rewrite (count_is _). forward.
        rewrite add64_repr. change (Int.unsigned (Int.repr 1)) with 1. rewrite one_more_counted by lia.
        entailer!.
      * rewrite chain_counted by lia. entailer!.
    + entailer!.
Qed.
