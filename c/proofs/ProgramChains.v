(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the chains (src/chains.h): all chains of a key walk together, longest first. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ChainOrder.
Local Open Scope Z_scope.

Definition t_chain_walk := Tstruct _shrincs_chain_walk noattr.
Definition t_sorted_chains := Tstruct _shrincs_sorted_chains noattr.

(* ---- One chain ---- *)

(* The address of a step: that of the key, with the chain and the step in its last two words. *)
Definition step_address (key_address : list byte) (chain step : Z) : list byte :=
  sublist 0 14 key_address ++ bytes_of (big_endian 4 chain) ++ bytes_of (big_endian 4 step).

(* The value a chain reaches from the index `start` after `count` steps. *)
Fixpoint walked (pk_seed key_address : list byte) (chain start : Z) (value : list byte) (count : nat) : list byte :=
  match count with
  | O => value
  | S fewer => tweakable_hash_bytes pk_seed (step_address key_address chain (start + Z.of_nat fewer))
      (walked pk_seed key_address chain start value fewer)
  end.

(* ---- What a walk over the chains of one key is given ---- *)

Record key_walk := {
  walk_key : list byte;            (* the address of the key *)
  walk_starts : list byte;         (* where each chain starts *)
  walk_steps : list byte;          (* the steps it makes *)
  walk_chains_per_key : Z;
  walk_key_pointer : val;
  walk_starts_pointer : val;
  walk_steps_pointer : val;
  walk_struct_share : share;
  walk_bytes_share : share }.

Definition chain_count (walk : key_walk) : Z := Zlength (walk_starts walk).
Definition start_of (walk : key_walk) (chain : Z) : Z := Byte.unsigned (Znth chain (walk_starts walk)).
Definition steps_of (walk : key_walk) (chain : Z) : Z := Byte.unsigned (Znth chain (walk_steps walk)).

Definition good_walk (walk : key_walk) : Prop :=
  readable_share (walk_struct_share walk) /\ readable_share (walk_bytes_share walk) /\ Zlength (walk_key walk) = 22 /\
  Zlength (walk_steps walk) = chain_count walk /\ 1 <= chain_count walk <= 140 /\
  chain_count walk <= walk_chains_per_key walk < 2 ^ 32 /\
  forall chain, 0 <= chain < chain_count walk -> start_of walk chain + steps_of walk chain <= 15.

(* The values are public. *)
Definition walk_at (walk : key_walk) (pointer : val) : mpred :=
  (data_at (walk_struct_share walk) t_chain_walk
     (walk_key_pointer walk, (Vlong (Int64.repr (walk_chains_per_key walk)), (walk_starts_pointer walk,
       (walk_steps_pointer walk, (Vlong (Int64.repr (chain_count walk)), Vint (Int.repr 0)))))) pointer
   * bytes_at (walk_bytes_share walk) (walk_key walk) (walk_key_pointer walk)
   * bytes_at (walk_bytes_share walk) (walk_starts walk) (walk_starts_pointer walk)
   * bytes_at (walk_bytes_share walk) (walk_steps walk) (walk_steps_pointer walk))%logic.

(* The values walked, one for each chain. *)
Definition good_values (walk : key_walk) (values : list (list byte)) : Prop :=
  Zlength values = chain_count walk /\ Forall (fun value => Zlength value = 16) values.

Definition value_after (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (count chain : Z) : list byte :=
  walked pk_seed (walk_key walk) chain (start_of walk chain) (Znth chain values) (Z.to_nat count).

(* ---- The chains in walking order ---- *)

Definition order_of (walk : key_walk) : list Z := walking_order (chain_count walk) (steps_of walk).

(* How many of its steps a chain has made once every chain was offered `offered` of them. *)
Definition made_after (walk : key_walk) (offered chain : Z) : Z := Z.min offered (steps_of walk chain).

(* The block of a chain after `count` steps: the address of the next step, and the value reached. *)
Definition block_of (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (chain count : Z) : list byte :=
  padded_tail (step_address (walk_key walk) chain (start_of walk chain + count)
    ++ value_after pk_seed walk values count chain).

Definition blocks_of (sorted : val) : val := field_address t_sorted_chains (DOT _blocks) sorted.
Definition outputs_of (sorted : val) : val := field_address t_sorted_chains (DOT _outputs) sorted.

Definition filled (bytes : list byte) : list val := map Vubyte bytes ++ Zrepeat Vundef (140 - Zlength bytes).

(* The chains of `order` at the first places, each with its block after the steps it has made. *)
Definition sorted_at (sorted_share : share) (pk_seed : list byte) (walk : key_walk) (values : list (list byte))
    (order : list Z) (made : Z -> Z) (sorted : val) : mpred :=
  (!! (field_compatible t_sorted_chains [] sorted /\ Zlength order <= 140 /\
        Forall (fun chain => 0 <= chain < chain_count walk) order) &&
   bytes_at sorted_share (concat (map (fun chain => block_of pk_seed walk values chain (made chain)) order))
     (blocks_of sorted)
   * data_at_ sorted_share (tarray tuchar (8960 - 64 * Zlength order))
       (offset_val (64 * Zlength order) (blocks_of sorted))
   * field_at sorted_share t_sorted_chains (DOT _start_indexes)
       (filled (map (fun chain => Znth chain (walk_starts walk)) order)) sorted
   * field_at sorted_share t_sorted_chains (DOT _positions) (filled (map Byte.repr order)) sorted
   * data_at_ sorted_share (tarray tuchar 2240) (outputs_of sorted)
   * field_at sorted_share t_sorted_chains (DOT _count) (Vlong (Int64.repr (Zlength order))) sorted
   * field_at sorted_share t_sorted_chains (DOT _secrecy) (Vint (Int.repr 0)) sorted
   * spacer sorted_share 11492 11496 sorted)%logic.

(* ---- The promises ---- *)

Definition chain_address_spec : ident * funspec :=
  DECLARE _shrincs_chain_address
  WITH address : val, walk_pointer : val, address_share : share, walk : key_walk, position : Z
  PRE [ tptr t_address, tptr t_chain_walk, tulong ]
    PROP (writable_share address_share; good_walk walk; 0 <= position < chain_count walk)
    PARAMS (address; walk_pointer; Vlong (Int64.repr position))
    SEP (data_at_ address_share t_address address; walk_at walk walk_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (sublist 0 14 (walk_key walk) ++ bytes_of (big_endian 4 position)
           ++ sublist 18 22 (walk_key walk)) address;
         walk_at walk walk_pointer).

Definition append_chain_spec : ident * funspec :=
  DECLARE _shrincs_append_chain
  WITH sorted : val, walk_pointer : val, value_pointer : val, sorted_share : share, value_share : share,
       pk_seed : list byte, walk : key_walk, values : list (list byte), order : list Z, position : Z
  PRE [ tptr t_sorted_chains, tptr t_chain_walk, tulong, tptr tuchar ]
    PROP (writable_share sorted_share; readable_share value_share; good_walk walk; good_values walk values;
          0 <= position < chain_count walk; Zlength order < 140)
    PARAMS (sorted; walk_pointer; Vlong (Int64.repr position); value_pointer)
    SEP (sorted_at sorted_share pk_seed walk values order (fun _ => 0) sorted; walk_at walk walk_pointer;
         bytes_at value_share (Znth position values) value_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (sorted_at sorted_share pk_seed walk values (order ++ [position]) (fun _ => 0) sorted;
         walk_at walk walk_pointer; bytes_at value_share (Znth position values) value_pointer).

Definition sort_longest_walks_first_spec : ident * funspec :=
  DECLARE _shrincs_sort_longest_walks_first
  WITH sorted : val, walk_pointer : val, values_pointer : val, sorted_share : share, values_share : share,
       pk_seed : list byte, walk : key_walk, values : list (list byte)
  PRE [ tptr t_sorted_chains, tptr t_chain_walk, tptr t_hash_value ]
    PROP (writable_share sorted_share; readable_share values_share; good_walk walk; good_values walk values)
    PARAMS (sorted; walk_pointer; values_pointer)
    SEP (data_at_ sorted_share t_sorted_chains sorted; walk_at walk walk_pointer;
         bytes_at values_share (concat values) values_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (sorted_at sorted_share pk_seed walk values (order_of walk) (fun _ => 0) sorted; walk_at walk walk_pointer;
         bytes_at values_share (concat values) values_pointer).

(* For each step, how many chains still have it to make. *)
Definition walking_counts (walk : key_walk) (limit : Z) : list val :=
  map (fun step => Vlong (Int64.repr (walking_count (steps_of walk) limit step))) (upto 15).

Definition count_walking_chains_spec : ident * funspec :=
  DECLARE _shrincs_count_walking_chains
  WITH counts : val, walk_pointer : val, counts_share : share, walk : key_walk
  PRE [ tptr tulong, tptr t_chain_walk ]
    PROP (writable_share counts_share; good_walk walk)
    PARAMS (counts; walk_pointer)
    SEP (data_at_ counts_share (tarray tulong 15) counts; walk_at walk walk_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at counts_share (tarray tulong 15) (walking_counts walk (chain_count walk)) counts;
         walk_at walk walk_pointer).

Definition sorted_step_spec : ident * funspec :=
  DECLARE _shrincs_sorted_step
  WITH sorted : val, hashes : val, sorted_share : share, hashes_share : share, pk_seed : list byte, walk : key_walk,
       values : list (list byte), step : Z, gv : globals
  PRE [ tptr t_sorted_chains, tptr t_tweakable_hash, tulong, tuint ]
    PROP (writable_share sorted_share; writable_share hashes_share; good_walk walk; good_values walk values;
          0 <= step < 15)
    PARAMS (sorted; hashes; Vlong (Int64.repr (walking_count (steps_of walk) (chain_count walk) step));
            Vint (Int.repr step))
    GLOBALS (gv)
    SEP (sorted_at sorted_share pk_seed walk values (order_of walk) (made_after walk step) sorted;
         hashes_at hashes_share pk_seed hashes; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (sorted_at sorted_share pk_seed walk values (order_of walk) (made_after walk (step + 1)) sorted;
         hashes_at hashes_share pk_seed hashes; constants_in_memory gv).

(* Every chain reaches the value that its steps give. *)
Definition values_walked (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) : list (list byte) :=
  map (fun chain => value_after pk_seed walk values (steps_of walk chain) chain) (upto (chain_count walk)).

Definition walk_chains_spec : ident * funspec :=
  DECLARE _shrincs_walk_chains
  WITH hashes : val, walk_pointer : val, values_pointer : val, hashes_share : share, values_share : share,
       pk_seed : list byte, walk : key_walk, values : list (list byte), gv : globals
  PRE [ tptr t_tweakable_hash, tptr t_chain_walk, tptr t_hash_value ]
    PROP (writable_share hashes_share; writable_share values_share; good_walk walk; good_values walk values)
    PARAMS (hashes; walk_pointer; values_pointer)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; walk_at walk walk_pointer;
         bytes_at values_share (concat values) values_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes; walk_at walk walk_pointer;
         bytes_at values_share (concat (values_walked pk_seed walk values)) values_pointer; constants_in_memory gv).

Definition chains_promises : funspecs :=
  [chain_address_spec; append_chain_spec; sort_longest_walks_first_spec; count_walking_chains_spec; sorted_step_spec;
   walk_chains_spec].

(* The functions proved, in the same order. *)
Definition chains_functions : list (ident * Clight.fundef) :=
  [(_shrincs_chain_address, Internal f_shrincs_chain_address);
   (_shrincs_append_chain, Internal f_shrincs_append_chain);
   (_shrincs_sort_longest_walks_first, Internal f_shrincs_sort_longest_walks_first);
   (_shrincs_count_walking_chains, Internal f_shrincs_count_walking_chains);
   (_shrincs_sorted_step, Internal f_shrincs_sorted_step);
   (_shrincs_walk_chains, Internal f_shrincs_walk_chains)].

Definition Gprog : funspecs := chains_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
