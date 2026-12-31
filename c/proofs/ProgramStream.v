(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the hash engine (src/engine.h), as every build has it without the SHA-2 instructions of
   ARM, and of the incremental SHA-256 (src/sha256_stream.h). *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStandardLibrary.
Local Open Scope Z_scope.

Definition t_hash_engine := Tstruct _shrincs_hash_engine noattr.
Definition t_stream := Tstruct _shrincs_sha256_stream noattr.
Definition t_byte_span := Tstruct _shrincs_byte_span noattr.

(* Bytes for the values of the specification. *)
Definition bytes_of (values : list nat) : list byte := map (fun value => Byte.repr (Z.of_nat value)) values.

(* SHA-256, from bytes to bytes. *)
Definition sha256_bytes (message : list byte) : list byte := bytes_of (sha256 (byte_values message)).

(* An engine in memory. The number of compressions it counts is not part of the promises. *)
Definition engine_at (engine_share : share) (pointer : val) : mpred :=
  EX engine : int, EX compressions : int64,
    data_at engine_share t_hash_engine (Vint engine, Vlong compressions) pointer.

Definition initial_state_in_memory (gv : globals) : mpred :=
  data_at Ers t_state (stored_words initial_hash) (gv _SHRINCS_INITIAL_STATE).

(* Bytes given to a hash. When there are none, the pointer may be null, and nothing is read. *)
Definition part_at (part_share : share) (part : list byte) (pointer : val) : mpred :=
  match part with
  | [] => !! is_pointer_or_null pointer && emp
  | _ => bytes_at part_share part pointer
  end.

(* ---- The engine ---- *)

(* One block into each hash value. *)
Definition compress_group (hashes : list hash_words) (blocks : list (list byte)) : list hash_words :=
  map (fun hash_and_block => compress (fst hash_and_block) (block_words (byte_values (snd hash_and_block))))
    (combine hashes blocks).

Definition whole_block (block : list byte) : Prop := Zlength block = 64.

Definition portable_lanes_spec : ident * funspec :=
  DECLARE _shrincs_portable_lanes
  WITH states_pointer : val, blocks_pointer : val, states_share : share, blocks_share : share,
       hashes : list hash_words, blocks : list (list byte), gv : globals
  PRE [ tptr t_state, tptr t_block, tulong ]
    PROP (writable_share states_share; readable_share blocks_share; Zlength hashes = Zlength blocks;
          Zlength blocks <= 4; Forall whole_block blocks)
    PARAMS (states_pointer; blocks_pointer; Vlong (Int64.repr (Zlength blocks)))
    GLOBALS (gv)
    SEP (data_at states_share (tarray t_state (Zlength blocks)) (map stored_words hashes) states_pointer;
         data_at blocks_share (tarray t_block (Zlength blocks)) (map (map Vubyte) blocks) blocks_pointer;
         constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at states_share (tarray t_state (Zlength blocks)) (map stored_words (compress_group hashes blocks))
           states_pointer;
         data_at blocks_share (tarray t_block (Zlength blocks)) (map (map Vubyte) blocks) blocks_pointer;
         constants_in_memory gv).

(* The groups of blocks, one after the other: each group has one block for each hash value. *)
Definition compress_lane_sequences_of_spec : ident * funspec :=
  DECLARE _shrincs_compress_lane_sequences_of
  WITH engine_pointer : val, states_pointer : val, blocks_pointer : val, engine_share : share, states_share : share,
       blocks_share : share, hashes : list hash_words, groups : list (list (list byte)), secrecy : int, gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong, tulong, tint ]
    PROP (writable_share engine_share; writable_share states_share; readable_share blocks_share;
          1 <= Zlength hashes <= 4;
          Forall (fun group => Zlength group = Zlength hashes /\ Forall whole_block group) groups)
    PARAMS (engine_pointer; states_pointer; blocks_pointer; Vlong (Int64.repr (Zlength hashes));
            Vlong (Int64.repr (Zlength groups)); Vint secrecy)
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

(* The whole blocks of one message. *)
Definition compress_blocks_of_spec : ident * funspec :=
  DECLARE _shrincs_compress_blocks_of
  WITH engine_pointer : val, state_pointer : val, blocks_pointer : val, engine_share : share, state_share : share,
       blocks_share : share, hash : hash_words, blocks : list byte, count : Z, secrecy : int, gv : globals
  PRE [ tptr t_hash_engine, tptr t_state, tptr t_block, tulong, tint ]
    PROP (writable_share engine_share; writable_share state_share; readable_share blocks_share;
          0 <= count; Zlength blocks = (64 * count)%Z)
    PARAMS (engine_pointer; state_pointer; blocks_pointer; Vlong (Int64.repr count); Vint secrecy)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words hash) state_pointer;
         bytes_at blocks_share blocks blocks_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer;
         data_at state_share t_state (stored_words (hash_blocks hash (byte_values blocks))) state_pointer;
         bytes_at blocks_share blocks blocks_pointer; constants_in_memory gv).

(* ---- The stream ---- *)

Definition copy_state_spec : ident * funspec :=
  DECLARE _shrincs_copy_state
  WITH destination : val, source : val, destination_share : share, source_share : share, hash : hash_words
  PRE [ tptr t_state, tptr t_state ]
    PROP (writable_share destination_share; readable_share source_share)
    PARAMS (destination; source)
    SEP (data_at_ destination_share t_state destination; data_at source_share t_state (stored_words hash) source)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at destination_share t_state (stored_words hash) destination;
         data_at source_share t_state (stored_words hash) source).

(* What a stream holds: a hash value, the pending block, how many of its bytes wait, how many bytes came. *)
Definition stream_contents (hash : hash_words) (pending : list byte) (waiting absorbed : Z) (secrecy : int)
    : reptype t_stream :=
  (stored_words hash, (map Vubyte pending,
    (Vlong (Int64.repr waiting), (Vlong (Int64.repr absorbed), Vint secrecy)))).

(* The bytes of a message after its last whole block. *)
Definition after_whole_blocks (message : list byte) : list byte :=
  sublist (Zlength message - Zlength message mod 64) (Zlength message) message.

(* The stream has absorbed `message`: its state is the hash value after the whole blocks, the bytes after them
   wait in the pending block, and it counts the bytes modulo 2 ^ 64. *)
Definition absorbed_at (stream_share : share) (message : list byte) (stream : val) : mpred :=
  EX pending : list byte, EX secrecy : int,
    !! (Zlength pending = 64 /\ sublist 0 (Zlength message mod 64) pending = after_whole_blocks message) &&
    data_at stream_share t_stream
      (stream_contents (hash_blocks initial_hash (byte_values message)) pending (Zlength message mod 64)
         (Zlength message) secrecy) stream.

(* A stream continues after a first message of whole blocks, whose hash value it is given. *)
Definition stream_resume_spec : ident * funspec :=
  DECLARE _shrincs_stream_resume
  WITH stream : val, state_pointer : val, stream_share : share, state_share : share, hash : hash_words,
       first : list byte
  PRE [ tptr t_stream, tptr t_state, tulong ]
    PROP (writable_share stream_share; readable_share state_share; Zlength first mod 64 = 0;
          hash = hash_blocks initial_hash (byte_values first))
    PARAMS (stream; state_pointer; Vlong (Int64.repr (Zlength first)))
    SEP (data_at_ stream_share t_stream stream; data_at state_share t_state (stored_words hash) state_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (absorbed_at stream_share first stream; data_at state_share t_state (stored_words hash) state_pointer).

Definition stream_init_spec : ident * funspec :=
  DECLARE _shrincs_stream_init
  WITH stream : val, stream_share : share, gv : globals
  PRE [ tptr t_stream ]
    PROP (writable_share stream_share)
    PARAMS (stream)
    GLOBALS (gv)
    SEP (data_at_ stream_share t_stream stream; initial_state_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (absorbed_at stream_share [] stream; initial_state_in_memory gv).

(* As many bytes as the pending block still takes, and no more than there are. *)
Definition stream_fill_pending_spec : ident * funspec :=
  DECLARE _shrincs_stream_fill_pending
  WITH stream : val, data_pointer : val, stream_share : share, data_share : share, hash : hash_words,
       pending : list byte, waiting : Z, absorbed : Z, secrecy : int, data : list byte
  PRE [ tptr t_stream, tptr tuchar, tulong ]
    PROP (writable_share stream_share; readable_share data_share; Zlength pending = 64; 0 <= waiting <= 64)
    PARAMS (stream; data_pointer; Vlong (Int64.repr (Zlength data)))
    SEP (data_at stream_share t_stream (stream_contents hash pending waiting absorbed secrecy) stream;
         bytes_at data_share data data_pointer)
  POST [ tulong ]
    EX copied : Z,
    PROP (copied = Z.min (Zlength data) (64 - waiting))
    RETURN (Vlong (Int64.repr copied))
    SEP (data_at stream_share t_stream
           (stream_contents hash
              (sublist 0 waiting pending ++ sublist 0 copied data ++ sublist (waiting + copied) 64 pending)
              (waiting + copied) absorbed secrecy) stream;
         bytes_at data_share data data_pointer).

(* The bytes given join the message absorbed. *)
Definition stream_update_spec : ident * funspec :=
  DECLARE _shrincs_stream_update
  WITH stream : val, engine_pointer : val, data_pointer : val, stream_share : share, engine_share : share,
       data_share : share, message : list byte, data : list byte, gv : globals
  PRE [ tptr t_stream, tptr t_hash_engine, tptr tuchar, tulong ]
    PROP (writable_share stream_share; writable_share engine_share; readable_share data_share)
    PARAMS (stream; engine_pointer; data_pointer; Vlong (Int64.repr (Zlength data)))
    GLOBALS (gv)
    SEP (absorbed_at stream_share message stream; engine_at engine_share engine_pointer;
         part_at data_share data data_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (absorbed_at stream_share (message ++ data) stream; engine_at engine_share engine_pointer;
         part_at data_share data data_pointer; constants_in_memory gv).

Definition state_to_digest_spec : ident * funspec :=
  DECLARE _shrincs_state_to_digest
  WITH digest : val, state_pointer : val, digest_share : share, state_share : share, hash : hash_words
  PRE [ tptr tuchar, tptr t_state ]
    PROP (writable_share digest_share; readable_share state_share)
    PARAMS (digest; state_pointer)
    SEP (data_at_ digest_share (tarray tuchar 32) digest; data_at state_share t_state (stored_words hash) state_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at digest_share (bytes_of (digest_bytes hash)) digest;
         data_at state_share t_state (stored_words hash) state_pointer).

Definition write_be64_spec : ident * funspec :=
  DECLARE _shrincs_write_be64
  WITH pointer : val, bytes_share : share, value : Z
  PRE [ tptr tuchar, tulong ]
    PROP (writable_share bytes_share; 0 <= value < 2 ^ 64)
    PARAMS (pointer; Vlong (Int64.repr value))
    SEP (data_at_ bytes_share (tarray tuchar 8) pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at bytes_share (bytes_of (big_endian 8 value)) pointer).

(* The SHA-256 of the message absorbed, below the length FIPS 180-4 allows. The stream is spent. *)
Definition stream_finalize_spec : ident * funspec :=
  DECLARE _shrincs_stream_finalize
  WITH stream : val, engine_pointer : val, digest : val, stream_share : share, engine_share : share,
       digest_share : share, message : list byte, gv : globals
  PRE [ tptr t_stream, tptr t_hash_engine, tptr tuchar ]
    PROP (writable_share stream_share; writable_share engine_share; writable_share digest_share;
          Zlength message < 2 ^ 61)
    PARAMS (stream; engine_pointer; digest)
    GLOBALS (gv)
    SEP (absorbed_at stream_share message stream; engine_at engine_share engine_pointer;
         data_at_ digest_share (tarray tuchar 32) digest; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at_ stream_share t_stream stream; engine_at engine_share engine_pointer;
         bytes_at digest_share (sha256_bytes message) digest; constants_in_memory gv).

(* ---- The hash of a message given in parts ---- *)

(* A part: where it is, how it is shared, its bytes. *)
Definition message_part := (val * share * list byte)%type.
Definition part_pointer (part : message_part) : val := fst (fst part).
Definition part_share (part : message_part) : share := snd (fst part).
Definition part_bytes (part : message_part) : list byte := snd part.

Definition span_of (part : message_part) : val * val :=
  (part_pointer part, Vlong (Int64.repr (Zlength (part_bytes part)))).

Fixpoint parts_at (parts : list message_part) : mpred :=
  match parts with
  | [] => emp
  | part :: others => (part_at (part_share part) (part_bytes part) (part_pointer part) * parts_at others)%logic
  end.

Definition sha256_of_parts_spec : ident * funspec :=
  DECLARE _shrincs_sha256_of_parts
  WITH engine_pointer : val, spans : val, digest : val, engine_share : share, spans_share : share,
       digest_share : share, parts : list message_part, gv : globals
  PRE [ tptr t_hash_engine, tptr t_byte_span, tulong, tptr tuchar ]
    PROP (writable_share engine_share; readable_share spans_share; writable_share digest_share;
          Forall (fun part => readable_share (part_share part)) parts;
          Zlength (concat (map part_bytes parts)) < 2 ^ 61)
    PARAMS (engine_pointer; spans; Vlong (Int64.repr (Zlength parts)); digest)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer;
         data_at spans_share (tarray t_byte_span (Zlength parts)) (map span_of parts) spans; parts_at parts;
         data_at_ digest_share (tarray tuchar 32) digest; constants_in_memory gv; initial_state_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer;
         data_at spans_share (tarray t_byte_span (Zlength parts)) (map span_of parts) spans; parts_at parts;
         bytes_at digest_share (sha256_bytes (concat (map part_bytes parts))) digest;
         constants_in_memory gv; initial_state_in_memory gv).

Definition stream_promises : funspecs :=
  [portable_lanes_spec; compress_lane_sequences_of_spec; compress_blocks_of_spec; copy_state_spec; stream_resume_spec;
   stream_init_spec; stream_fill_pending_spec; stream_update_spec; state_to_digest_spec; write_be64_spec;
   stream_finalize_spec; sha256_of_parts_spec].

(* The functions proved, in the same order. *)
Definition stream_functions : list (ident * Clight.fundef) :=
  [(_shrincs_portable_lanes, Internal f_shrincs_portable_lanes);
   (_shrincs_compress_lane_sequences_of, Internal f_shrincs_compress_lane_sequences_of);
   (_shrincs_compress_blocks_of, Internal f_shrincs_compress_blocks_of);
   (_shrincs_copy_state, Internal f_shrincs_copy_state);
   (_shrincs_stream_resume, Internal f_shrincs_stream_resume);
   (_shrincs_stream_init, Internal f_shrincs_stream_init);
   (_shrincs_stream_fill_pending, Internal f_shrincs_stream_fill_pending);
   (_shrincs_stream_update, Internal f_shrincs_stream_update);
   (_shrincs_state_to_digest, Internal f_shrincs_state_to_digest);
   (_shrincs_write_be64, Internal f_shrincs_write_be64);
   (_shrincs_stream_finalize, Internal f_shrincs_stream_finalize);
   (_shrincs_sha256_of_parts, Internal f_shrincs_sha256_of_parts)].

(* What the proofs of these functions count on. *)
Definition Gprog : funspecs :=
  stream_promises ++ [compress_block_spec; compress_two_blocks_spec] ++ standard_library.
