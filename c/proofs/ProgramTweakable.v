(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the addresses (src/address.h), of the hashes of one block (src/engine.h) and of the
   tweakable hashes (src/tweakable.h). *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes ProgramSha256
  ProgramStandardLibrary ProgramStream.
Local Open Scope Z_scope.

Definition t_address_prefix := Tstruct _shrincs_address_prefix noattr.
Definition t_tweakable_hash := Tstruct _shrincs_tweakable_hash noattr.

(* ---- Addresses ---- *)

Definition write_be32_spec : ident * funspec :=
  DECLARE _shrincs_write_be32
  WITH pointer : val, bytes_share : share, value : int
  PRE [ tptr tuchar, tuint ]
    PROP (writable_share bytes_share)
    PARAMS (pointer; Vint value)
    SEP (data_at_ bytes_share (tarray tuchar 4) pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at bytes_share (bytes_of (big_endian 4 (Int.unsigned value))) pointer).

(* The common prefix of the addresses: a height on one byte, an index on eight. *)
Definition prefix_at (prefix_share : share) (height index : Z) (pointer : val) : mpred :=
  data_at prefix_share t_address_prefix (Vint (Int.repr height), Vlong (Int64.repr index)) pointer.

Definition address_write_spec : ident * funspec :=
  DECLARE _shrincs_address_write
  WITH address : val, prefix : val, address_share : share, prefix_share : share, height : Z, index : Z,
       address_type : Z, word1 : int, word2 : int, word3 : int
  PRE [ tptr t_address, tptr t_address_prefix, tint, tuint, tuint, tuint ]
    PROP (writable_share address_share; readable_share prefix_share; 0 <= height < 256; 0 <= index < 2 ^ 64;
          0 <= address_type < 256)
    PARAMS (address; prefix; Vint (Int.repr address_type); Vint word1; Vint word2; Vint word3)
    SEP (data_at_ address_share t_address address; prefix_at prefix_share height index prefix)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (pack_address height index address_type (Int.unsigned word1)
           (Int.unsigned word2) (Int.unsigned word3))) address;
         prefix_at prefix_share height index prefix).

(* The addresses that depend on a node alone. *)
Definition node_address_spec (name : ident) (address_of : Z -> Z -> list nat) : ident * funspec :=
  DECLARE name
  WITH address : val, prefix : val, address_share : share, prefix_share : share, height : Z, index : Z
  PRE [ tptr t_address, tptr t_address_prefix ]
    PROP (writable_share address_share; readable_share prefix_share; 0 <= height < 256; 0 <= index < 2 ^ 64)
    PARAMS (address; prefix)
    SEP (data_at_ address_share t_address address; prefix_at prefix_share height index prefix)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (address_of height index)) address;
         prefix_at prefix_share height index prefix).

Definition address_write_wots_c_public_key_spec :=
  node_address_spec _shrincs_address_write_wots_c_public_key wots_c_public_key_address.
Definition address_write_wots_c_grind_spec :=
  node_address_spec _shrincs_address_write_wots_c_grind wots_c_grind_address.
Definition address_write_fxmss_tree_spec :=
  node_address_spec _shrincs_address_write_fxmss_tree fxmss_tree_address.

Definition address_write_wots_c_hash_spec : ident * funspec :=
  DECLARE _shrincs_address_write_wots_c_hash
  WITH address : val, prefix : val, address_share : share, prefix_share : share, height : Z, index : Z,
       chain_index : int
  PRE [ tptr t_address, tptr t_address_prefix, tuint ]
    PROP (writable_share address_share; readable_share prefix_share; 0 <= height < 256; 0 <= index < 2 ^ 64)
    PARAMS (address; prefix; Vint chain_index)
    SEP (data_at_ address_share t_address address; prefix_at prefix_share height index prefix)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (wots_c_hash_address height index (Int.unsigned chain_index) 0)) address;
         prefix_at prefix_share height index prefix).

(* ---- One block from the state of a key ---- *)

(* The first 16 bytes of the digest that one more block gives. *)
Definition block_hash (start : hash_words) (block : list byte) : list byte :=
  bytes_of (firstn 16 (digest_bytes (compress start (block_words (byte_values block))))).

Definition truncated_digest_spec : ident * funspec :=
  DECLARE _shrincs_truncated_digest
  WITH output : val, state_pointer : val, output_share : share, state_share : share, hash : hash_words
  PRE [ tptr tuchar, tptr t_state ]
    PROP (writable_share output_share; readable_share state_share)
    PARAMS (output; state_pointer)
    SEP (data_at_ output_share (tarray tuchar 16) output; data_at state_share t_state (stored_words hash) state_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at output_share (bytes_of (firstn 16 (digest_bytes hash))) output;
         data_at state_share t_state (stored_words hash) state_pointer).

(* The three functions that pass their blocks on, and the public blocks of one message. *)
Definition compress_lanes_spec : ident * funspec :=
  DECLARE _shrincs_compress_lanes
  WITH engine_pointer : val, states_pointer : val, blocks_pointer : val, engine_share : share, states_share : share,
       blocks_share : share, hashes : list hash_words, blocks : list (list byte), gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong ]
    PROP (writable_share engine_share; writable_share states_share; readable_share blocks_share;
          1 <= Zlength hashes <= 4; Zlength blocks = Zlength hashes; Forall whole_block blocks)
    PARAMS (engine_pointer; states_pointer; blocks_pointer; Vlong (Int64.repr (Zlength hashes)))
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer;
         data_at states_share (tarray t_state (Zlength hashes)) (map stored_words hashes) states_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer;
         data_at states_share (tarray t_state (Zlength hashes)) (map stored_words (compress_group hashes blocks))
           states_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer; constants_in_memory gv).

Definition compress_lane_sequences_spec : ident * funspec :=
  DECLARE _shrincs_compress_lane_sequences
  WITH engine_pointer : val, states_pointer : val, blocks_pointer : val, engine_share : share, states_share : share,
       blocks_share : share, hashes : list hash_words, groups : list (list (list byte)), gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong, tulong ]
    PROP (writable_share engine_share; writable_share states_share; readable_share blocks_share;
          1 <= Zlength hashes <= 4;
          Forall (fun group => Zlength group = Zlength hashes /\ Forall whole_block group) groups)
    PARAMS (engine_pointer; states_pointer; blocks_pointer; Vlong (Int64.repr (Zlength hashes));
            Vlong (Int64.repr (Zlength groups)))
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer;
         data_at states_share (tarray t_state (Zlength hashes)) (map stored_words hashes) states_pointer;
         bytes_at blocks_share (concat (concat groups)) blocks_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer;
         data_at states_share (tarray t_state (Zlength hashes)) (map stored_words (fold_left compress_group groups hashes))
           states_pointer;
         bytes_at blocks_share (concat (concat groups)) blocks_pointer; constants_in_memory gv).

Definition compress_block_of_engine_spec : ident * funspec :=
  DECLARE _shrincs_compress_block
  WITH engine_pointer : val, state_pointer : val, block_pointer : val, engine_share : share, state_share : share,
       block_share : share, hash : hash_words, block : list byte, gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block ]
    PROP (writable_share engine_share; writable_share state_share; readable_share block_share; whole_block block)
    PARAMS (engine_pointer; state_pointer; block_pointer)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words hash) state_pointer;
         bytes_at block_share block block_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer;
         data_at state_share t_state (stored_words (compress hash (block_words (byte_values block)))) state_pointer;
         bytes_at block_share block block_pointer; constants_in_memory gv).

(* One to four blocks, then any number of them. The values are public: nothing is wiped. *)
Definition hash_lanes_from_state_spec : ident * funspec :=
  DECLARE _shrincs_hash_lanes_from_state
  WITH engine_pointer : val, state_pointer : val, blocks_pointer : val, outputs : val, engine_share : share,
       state_share : share, blocks_share : share, outputs_share : share, start : hash_words, blocks : list (list byte),
       gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong, tptr t_hash_value, tint ]
    PROP (writable_share engine_share; readable_share state_share; readable_share blocks_share;
          writable_share outputs_share; 1 <= Zlength blocks <= 4; Forall whole_block blocks)
    PARAMS (engine_pointer; state_pointer; blocks_pointer; Vlong (Int64.repr (Zlength blocks)); outputs;
            Vint (Int.repr 0))
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer;
         data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer;
         bytes_at outputs_share (concat (map (block_hash start) blocks)) outputs; constants_in_memory gv).

Definition hash_from_state_spec : ident * funspec :=
  DECLARE _shrincs_hash_from_state
  WITH engine_pointer : val, state_pointer : val, blocks_pointer : val, outputs : val, engine_share : share,
       state_share : share, blocks_share : share, outputs_share : share, start : hash_words, blocks : list (list byte),
       gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong, tptr t_hash_value, tint ]
    PROP (writable_share engine_share; readable_share state_share; readable_share blocks_share;
          writable_share outputs_share; Forall whole_block blocks)
    PARAMS (engine_pointer; state_pointer; blocks_pointer; Vlong (Int64.repr (Zlength blocks)); outputs;
            Vint (Int.repr 0))
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer;
         data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer;
         bytes_at outputs_share (concat (map (block_hash start) blocks)) outputs; constants_in_memory gv).

(* ---- The hashes of one key ---- *)

(* The state after pk_seed and its zeros. *)
Definition seeded_state (pk_seed : list byte) : hash_words :=
  hash_blocks initial_hash (byte_values (pk_seed ++ Zrepeat Byte.zero 48)).

Definition hashes_at (hashes_share : share) (pk_seed : list byte) (pointer : val) : mpred :=
  EX engine : int, EX compressions : int64,
    !! (Zlength pk_seed = 16) &&
    data_at hashes_share t_tweakable_hash ((Vint engine, Vlong compressions), stored_words (seeded_state pk_seed)) pointer.

(* The hashes of the BIP, from bytes to bytes. *)
Definition tweakable_hash_bytes (pk_seed address input : list byte) : list byte :=
  bytes_of (tweakable_hash (byte_values pk_seed) (byte_values address) (byte_values input)).
Definition grind_hash_bytes (pk_seed address digest : list byte) (counter : Z) : list byte :=
  bytes_of (grind_hash (byte_values pk_seed) (byte_values address) (byte_values digest) counter).

(* The last block of a message whose length before it is 64 bytes, and whose last bytes are `tail`. *)
Definition padded_tail (tail : list byte) : list byte :=
  tail ++ [Byte.repr 128] ++ Zrepeat Byte.zero (55 - Zlength tail) ++ bytes_of (big_endian 8 (8 * (64 + Zlength tail))).

Definition one_block_template_spec : ident * funspec :=
  DECLARE _shrincs_one_block_template
  WITH block_pointer : val, block_share : share, tail_length : Z
  PRE [ tptr t_block, tulong ]
    PROP (writable_share block_share; 0 <= tail_length <= 55)
    PARAMS (block_pointer; Vlong (Int64.repr tail_length))
    SEP (data_at_ block_share (tarray tuchar 64) block_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at block_share (padded_tail (Zrepeat Byte.zero tail_length)) block_pointer).

Definition tweakable_init_spec : ident * funspec :=
  DECLARE _shrincs_tweakable_init
  WITH hashes : val, seed_pointer : val, hashes_share : share, seed_share : share, engine : int, pk_seed : list byte,
       gv : globals
  PRE [ tptr t_tweakable_hash, tint, tptr tuchar ]
    PROP (writable_share hashes_share; readable_share seed_share; Zlength pk_seed = 16)
    PARAMS (hashes; Vint engine; seed_pointer)
    GLOBALS (gv)
    SEP (data_at_ hashes_share t_tweakable_hash hashes; bytes_at seed_share pk_seed seed_pointer;
         constants_in_memory gv; initial_state_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at seed_share pk_seed seed_pointer;
         constants_in_memory gv; initial_state_in_memory gv).

Definition f_block_spec : ident * funspec :=
  DECLARE _shrincs_f_block
  WITH block_pointer : val, address_pointer : val, input_pointer : val, block_share : share, address_share : share,
       input_share : share, address : list byte, input : list byte
  PRE [ tptr t_block, tptr t_address, tptr tuchar ]
    PROP (writable_share block_share; readable_share address_share; readable_share input_share; Zlength address = 22;
          Zlength input = 16)
    PARAMS (block_pointer; address_pointer; input_pointer)
    SEP (data_at_ block_share (tarray tuchar 64) block_pointer; bytes_at address_share address address_pointer;
         bytes_at input_share input input_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at block_share (padded_tail (address ++ input)) block_pointer;
         bytes_at address_share address address_pointer; bytes_at input_share input input_pointer).

Definition h_block_spec : ident * funspec :=
  DECLARE _shrincs_h_block
  WITH block_pointer : val, address_pointer : val, left_pointer : val, right_pointer : val, block_share : share,
       address_share : share, left_share : share, right_share : share, address : list byte, left : list byte,
       right : list byte
  PRE [ tptr t_block, tptr t_address, tptr tuchar, tptr tuchar ]
    PROP (writable_share block_share; readable_share address_share; readable_share left_share;
          readable_share right_share; Zlength address = 22; Zlength left = 16; Zlength right = 16)
    PARAMS (block_pointer; address_pointer; left_pointer; right_pointer)
    SEP (data_at_ block_share (tarray tuchar 64) block_pointer; bytes_at address_share address address_pointer;
         bytes_at left_share left left_pointer; bytes_at right_share right right_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at block_share (padded_tail (address ++ left ++ right)) block_pointer;
         bytes_at address_share address address_pointer; bytes_at left_share left left_pointer;
         bytes_at right_share right right_pointer).

(* What H_grind hashes after the seed. *)
Definition grind_tail (address digest : list byte) (counter : Z) : list byte :=
  sublist 0 10 address ++ digest ++ Zrepeat Byte.zero 8 ++ bytes_of (big_endian 2 counter).

Definition grind_block_spec : ident * funspec :=
  DECLARE _shrincs_grind_block
  WITH block_pointer : val, address_pointer : val, digest_pointer : val, block_share : share, address_share : share,
       digest_share : share, address : list byte, digest : list byte, counter : Z
  PRE [ tptr t_block, tptr t_address, tptr tuchar, tushort ]
    PROP (writable_share block_share; readable_share address_share; readable_share digest_share; Zlength address = 22;
          Zlength digest = 32; 0 <= counter < 2 ^ 16)
    PARAMS (block_pointer; address_pointer; digest_pointer; Vint (Int.repr counter))
    SEP (data_at_ block_share (tarray tuchar 64) block_pointer; bytes_at address_share address address_pointer;
         bytes_at digest_share digest digest_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at block_share (padded_tail (grind_tail address digest counter)) block_pointer;
         bytes_at address_share address address_pointer; bytes_at digest_share digest digest_pointer).

(* The block of the next step of a chain: another hash index, another value. *)
Definition set_chain_step_spec : ident * funspec :=
  DECLARE _shrincs_set_chain_step
  WITH block_pointer : val, value_pointer : val, block_share : share, value_share : share, address : list byte,
       before : list byte, value : list byte, hash_index : int
  PRE [ tptr t_block, tuint, tptr tuchar ]
    PROP (writable_share block_share; readable_share value_share; Zlength address = 22; Zlength before = 16;
          Zlength value = 16)
    PARAMS (block_pointer; Vint hash_index; value_pointer)
    SEP (bytes_at block_share (padded_tail (address ++ before)) block_pointer; bytes_at value_share value value_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at block_share
           (padded_tail ((sublist 0 18 address ++ bytes_of (big_endian 4 (Int.unsigned hash_index))) ++ value))
           block_pointer;
         bytes_at value_share value value_pointer).

Definition chain_value_spec : ident * funspec :=
  DECLARE _shrincs_chain_value
  WITH value_pointer : val, block_pointer : val, value_share : share, block_share : share, address : list byte,
       value : list byte
  PRE [ tptr tuchar, tptr t_block ]
    PROP (writable_share value_share; readable_share block_share; Zlength address = 22; Zlength value = 16)
    PARAMS (value_pointer; block_pointer)
    SEP (data_at_ value_share (tarray tuchar 16) value_pointer;
         bytes_at block_share (padded_tail (address ++ value)) block_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at value_share value value_pointer;
         bytes_at block_share (padded_tail (address ++ value)) block_pointer).

(* Each block hashed from the state of the key, into the output at its place. *)
Definition hash_blocks_of_spec : ident * funspec :=
  DECLARE _shrincs_hash_blocks_of
  WITH hashes : val, blocks_pointer : val, outputs : val, hashes_share : share, blocks_share : share,
       outputs_share : share, pk_seed : list byte, blocks : list (list byte), gv : globals
  PRE [ tptr t_tweakable_hash, tptr t_block, tulong, tptr t_hash_value, tint ]
    PROP (writable_share hashes_share; readable_share blocks_share; writable_share outputs_share;
          Forall whole_block blocks)
    PARAMS (hashes; blocks_pointer; Vlong (Int64.repr (Zlength blocks)); outputs; Vint (Int.repr 0))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at blocks_share (concat blocks) blocks_pointer;
         data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at blocks_share (concat blocks) blocks_pointer;
         bytes_at outputs_share (concat (map (block_hash (seeded_state pk_seed)) blocks)) outputs;
         constants_in_memory gv).

Definition hash_blocks_spec : ident * funspec :=
  DECLARE _shrincs_hash_blocks
  WITH hashes : val, blocks_pointer : val, outputs : val, hashes_share : share, blocks_share : share,
       outputs_share : share, pk_seed : list byte, blocks : list (list byte), gv : globals
  PRE [ tptr t_tweakable_hash, tptr t_block, tulong, tptr t_hash_value ]
    PROP (writable_share hashes_share; readable_share blocks_share; writable_share outputs_share;
          Forall whole_block blocks)
    PARAMS (hashes; blocks_pointer; Vlong (Int64.repr (Zlength blocks)); outputs)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at blocks_share (concat blocks) blocks_pointer;
         data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at blocks_share (concat blocks) blocks_pointer;
         bytes_at outputs_share (concat (map (block_hash (seeded_state pk_seed)) blocks)) outputs;
         constants_in_memory gv).

(* H of the BIP. The output is a place of its own. *)
Definition node_hash_spec : ident * funspec :=
  DECLARE _shrincs_node_hash
  WITH hashes : val, output : val, address_pointer : val, left_pointer : val, right_pointer : val,
       hashes_share : share, output_share : share, address_share : share, left_share : share, right_share : share,
       pk_seed : list byte, address : list byte, left : list byte, right : list byte, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_address, tptr tuchar, tptr tuchar ]
    PROP (writable_share hashes_share; writable_share output_share; readable_share address_share;
          readable_share left_share; readable_share right_share; Zlength address = 22; Zlength left = 16;
          Zlength right = 16)
    PARAMS (hashes; output; address_pointer; left_pointer; right_pointer)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ output_share (tarray tuchar 16) output;
         bytes_at address_share address address_pointer; bytes_at left_share left left_pointer;
         bytes_at right_share right right_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at output_share (tweakable_hash_bytes pk_seed address (left ++ right)) output;
         bytes_at address_share address address_pointer; bytes_at left_share left left_pointer;
         bytes_at right_share right right_pointer; constants_in_memory gv).

(* H_grind of the BIP. *)
Definition grind_hash_spec : ident * funspec :=
  DECLARE _shrincs_grind_hash
  WITH hashes : val, output : val, address_pointer : val, digest_pointer : val, hashes_share : share,
       output_share : share, address_share : share, digest_share : share, pk_seed : list byte, address : list byte,
       digest : list byte, counter : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_address, tptr tuchar, tushort ]
    PROP (writable_share hashes_share; writable_share output_share; readable_share address_share;
          readable_share digest_share; Zlength address = 22; Zlength digest = 32; 0 <= counter < 2 ^ 16)
    PARAMS (hashes; output; address_pointer; digest_pointer; Vint (Int.repr counter))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ output_share (tarray tuchar 16) output;
         bytes_at address_share address address_pointer; bytes_at digest_share digest digest_pointer;
         constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at output_share (grind_hash_bytes pk_seed address digest counter) output;
         bytes_at address_share address address_pointer; bytes_at digest_share digest digest_pointer;
         constants_in_memory gv).

(* T_sf of the BIP, and T_sl and T_k: an input of any length whose hash FIPS 180-4 allows. *)
Definition compress_values_spec : ident * funspec :=
  DECLARE _shrincs_compress_values
  WITH hashes : val, output : val, address_pointer : val, input_pointer : val, hashes_share : share,
       output_share : share, address_share : share, input_share : share, pk_seed : list byte, address : list byte,
       input : list byte, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_address, tptr tuchar, tulong ]
    PROP (writable_share hashes_share; writable_share output_share; readable_share address_share;
          readable_share input_share; Zlength address = 22; 86 + Zlength input < 2 ^ 61)
    PARAMS (hashes; output; address_pointer; input_pointer; Vlong (Int64.repr (Zlength input)))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ output_share (tarray tuchar 16) output;
         bytes_at address_share address address_pointer; part_at input_share input input_pointer;
         constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at output_share (tweakable_hash_bytes pk_seed address input) output;
         bytes_at address_share address address_pointer; part_at input_share input input_pointer;
         constants_in_memory gv).

Definition hash_engine_init_spec : ident * funspec :=
  DECLARE _shrincs_hash_engine_init
  WITH engine_pointer : val, engine_share : share, engine : int
  PRE [ tptr t_hash_engine, tint ]
    PROP (writable_share engine_share)
    PARAMS (engine_pointer; Vint engine)
    SEP (data_at_ engine_share t_hash_engine engine_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer).

Definition tweakable_promises : funspecs :=
  [write_be32_spec; address_write_spec; address_write_wots_c_hash_spec; address_write_wots_c_public_key_spec;
   address_write_wots_c_grind_spec; address_write_fxmss_tree_spec; truncated_digest_spec; compress_lane_sequences_spec;
   compress_lanes_spec; compress_block_of_engine_spec; hash_lanes_from_state_spec; hash_from_state_spec;
   hash_engine_init_spec; one_block_template_spec; tweakable_init_spec; f_block_spec; h_block_spec; grind_block_spec;
   set_chain_step_spec; chain_value_spec; hash_blocks_of_spec; hash_blocks_spec; node_hash_spec; grind_hash_spec;
   compress_values_spec].

(* The functions proved, in the same order. *)
Definition tweakable_functions : list (ident * Clight.fundef) :=
  [(_shrincs_write_be32, Internal f_shrincs_write_be32);
   (_shrincs_address_write, Internal f_shrincs_address_write);
   (_shrincs_address_write_wots_c_hash, Internal f_shrincs_address_write_wots_c_hash);
   (_shrincs_address_write_wots_c_public_key, Internal f_shrincs_address_write_wots_c_public_key);
   (_shrincs_address_write_wots_c_grind, Internal f_shrincs_address_write_wots_c_grind);
   (_shrincs_address_write_fxmss_tree, Internal f_shrincs_address_write_fxmss_tree);
   (_shrincs_truncated_digest, Internal f_shrincs_truncated_digest);
   (_shrincs_compress_lane_sequences, Internal f_shrincs_compress_lane_sequences);
   (_shrincs_compress_lanes, Internal f_shrincs_compress_lanes);
   (_shrincs_compress_block, Internal f_shrincs_compress_block);
   (_shrincs_hash_lanes_from_state, Internal f_shrincs_hash_lanes_from_state);
   (_shrincs_hash_from_state, Internal f_shrincs_hash_from_state);
   (_shrincs_hash_engine_init, Internal f_shrincs_hash_engine_init);
   (_shrincs_one_block_template, Internal f_shrincs_one_block_template);
   (_shrincs_tweakable_init, Internal f_shrincs_tweakable_init);
   (_shrincs_f_block, Internal f_shrincs_f_block);
   (_shrincs_h_block, Internal f_shrincs_h_block);
   (_shrincs_grind_block, Internal f_shrincs_grind_block);
   (_shrincs_set_chain_step, Internal f_shrincs_set_chain_step);
   (_shrincs_chain_value, Internal f_shrincs_chain_value);
   (_shrincs_hash_blocks_of, Internal f_shrincs_hash_blocks_of);
   (_shrincs_hash_blocks, Internal f_shrincs_hash_blocks);
   (_shrincs_node_hash, Internal f_shrincs_node_hash);
   (_shrincs_grind_hash, Internal f_shrincs_grind_hash);
   (_shrincs_compress_values, Internal f_shrincs_compress_values)].

(* What the proofs of these functions count on. *)
Definition Gprog : funspecs := tweakable_promises ++ stream_promises ++ standard_library.
