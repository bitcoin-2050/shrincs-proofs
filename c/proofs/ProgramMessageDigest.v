(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the digest a stateful signature signs (src/message_digest.h). *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable.
Local Open Scope Z_scope.

Definition t_bound_message := Tstruct _shrincs_bound_message noattr.
Definition t_digest_key := Tstruct _shrincs_digest_key noattr.

(* The nine bytes `leaf` of H_msg_sf: the height, then the index. *)
Definition leaf_position (height index : Z) : list byte := bytes_of (big_endian 1 height ++ big_endian 8 index).

Definition encode_leaf_position_spec : ident * funspec :=
  DECLARE _shrincs_encode_leaf_position
  WITH position : val, position_share : share, height : Z, index : Z
  PRE [ tptr tuchar, tuchar, tuint ]
    PROP (writable_share position_share; 0 <= height < 256; 0 <= index < 2 ^ 32)
    PARAMS (position; Vint (Int.repr height); Vint (Int.repr index))
    SEP (data_at_ position_share (tarray tuchar 9) position)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at position_share (leaf_position height index) position).

(* ---- The bound message ---- *)

(* The two bytes before the context: a zero, then its length. *)
Definition bound_header (context_length : Z) : list byte := [Byte.zero; Byte.repr context_length].

(* Its header is inside the structure, and its first part points to it. *)
Definition header_of (bound : val) : val := field_address t_bound_message (DOT _prefix) bound.
Definition spans_of (bound : val) : val := field_address t_bound_message (DOT _parts) bound.

Definition bound_parts (bound_share : share) (context_length : Z) (others : list message_part) (bound : val)
    : list message_part :=
  (header_of bound, bound_share, bound_header context_length) :: others.

Definition bound_message_at (bound_share : share) (context_length : Z) (others : list message_part) (bound : val)
    : mpred :=
  (!! (field_compatible t_bound_message [] bound /\ Zlength others = 3) &&
   data_at bound_share (tarray t_byte_span 4) (map span_of (bound_parts bound_share context_length others bound))
     (spans_of bound)
   * spacer bound_share 2 8 bound * parts_at (bound_parts bound_share context_length others bound))%logic.

(* What it says, in hashing order. *)
Definition bound_bytes (context_length : Z) (others : list message_part) : list byte :=
  bound_header context_length ++ concat (map part_bytes others).

Definition bound_message_init_spec : ident * funspec :=
  DECLARE _shrincs_bound_message_init
  WITH bound : val, bound_share : share, context : message_part, root : message_part, message : message_part
  PRE [ tptr t_bound_message, tptr tuchar, tulong, tptr tuchar, tptr tuchar, tulong ]
    PROP (writable_share bound_share; Zlength (part_bytes context) <= 255; Zlength (part_bytes root) = 16)
    PARAMS (bound; part_pointer context; Vlong (Int64.repr (Zlength (part_bytes context))); part_pointer root;
            part_pointer message; Vlong (Int64.repr (Zlength (part_bytes message))))
    SEP (data_at_ bound_share t_bound_message bound; parts_at [context; root; message])
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bound_message_at bound_share (Zlength (part_bytes context)) [context; root; message] bound).

(* ---- The parts of a digest ---- *)

(* A digest key is three pointers: to the randomizer, to pk_seed and to the root of the path. *)
Definition digest_key_at (key_share : share) (randomizer public_seed root : message_part) (key : val) : mpred :=
  data_at key_share t_digest_key (part_pointer randomizer, (part_pointer public_seed, part_pointer root)) key.

Definition hash_value_part (part : message_part) : Prop := Zlength (part_bytes part) = 16.

(* The spans of the key, of the position when there is one, then of the message. *)
Definition digest_parts_spec : ident * funspec :=
  DECLARE _shrincs_digest_parts
  WITH spans : val, key : val, extra_pointer : val, bound : val, spans_share : share, key_share : share,
       bound_share : share, randomizer : message_part, public_seed : message_part, root : message_part,
       extra_length : Z, others : list message_part, context_length : Z
  PRE [ tptr t_byte_span, tptr t_digest_key, tptr tuchar, tulong, tptr t_bound_message ]
    PROP (writable_share spans_share; readable_share key_share; readable_share bound_share;
          Forall hash_value_part [randomizer; public_seed; root]; 0 <= extra_length < 2 ^ 32;
          is_pointer_or_null extra_pointer)
    PARAMS (spans; key; extra_pointer; Vlong (Int64.repr extra_length); bound)
    SEP (data_at_ spans_share (tarray t_byte_span 8) spans; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bound_message_at bound_share context_length others bound)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (if extra_length =? 0 then 7 else 8)))
    SEP (data_at spans_share (tarray t_byte_span 8)
           (map span_of [randomizer; public_seed; root]
            ++ (if extra_length =? 0 then [] else [(extra_pointer, Vlong (Int64.repr extra_length))])
            ++ map span_of (bound_parts bound_share context_length others bound)
            ++ (if extra_length =? 0 then [(Vundef, Vundef)] else [])) spans;
         digest_key_at key_share randomizer public_seed root key; parts_at [randomizer; public_seed; root];
         bound_message_at bound_share context_length others bound).

(* ---- H_msg_sf ---- *)

Definition outer_digest_spec : ident * funspec :=
  DECLARE _shrincs_outer_digest
  WITH engine_pointer : val, key : val, inner_pointer : val, trailer_pointer : val, digest : val, engine_share : share,
       key_share : share, inner_share : share, trailer_share : share, digest_share : share, randomizer : message_part,
       public_seed : message_part, root : message_part, inner : list byte, trailer : list byte, gv : globals
  PRE [ tptr t_hash_engine, tptr t_digest_key, tptr tuchar, tptr tuchar, tulong, tptr tuchar ]
    PROP (writable_share engine_share; readable_share key_share; readable_share inner_share;
          readable_share trailer_share; writable_share digest_share;
          Forall (fun part => readable_share (part_share part)) [randomizer; public_seed; root];
          Forall hash_value_part [randomizer; public_seed; root]; Zlength inner = 32; 0 < Zlength trailer <= 9)
    PARAMS (engine_pointer; key; inner_pointer; trailer_pointer; Vlong (Int64.repr (Zlength trailer)); digest)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bytes_at inner_share inner inner_pointer;
         bytes_at trailer_share trailer trailer_pointer; data_at_ digest_share (tarray tuchar 32) digest;
         constants_in_memory gv; initial_state_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bytes_at inner_share inner inner_pointer;
         bytes_at trailer_share trailer trailer_pointer;
         bytes_at digest_share (sha256_bytes (part_bytes randomizer ++ part_bytes public_seed ++ inner ++ trailer)) digest;
         constants_in_memory gv; initial_state_in_memory gv).

(* H_msg_sf of the BIP, from bytes to bytes. *)
Definition stateful_digest_bytes (randomizer pk_seed sf_root : list byte) (height index : Z) (message : list byte)
    : list byte :=
  bytes_of (stateful_message_digest (byte_values randomizer) (byte_values pk_seed) (byte_values sf_root) height index
    (byte_values message)).

Definition stateful_message_digest_spec : ident * funspec :=
  DECLARE _shrincs_stateful_message_digest
  WITH engine_pointer : val, key : val, position : val, bound : val, digest : val, engine_share : share,
       key_share : share, position_share : share, bound_share : share, digest_share : share,
       key_parts : message_part * message_part * message_part, others : list message_part, context_length : Z,
       place : Z * Z, gv : globals
  PRE [ tptr t_hash_engine, tptr t_digest_key, tptr tuchar, tptr t_bound_message, tptr tuchar ]
    let '(randomizer, public_seed, root) := key_parts in
    let '(height, index) := place in
    PROP (writable_share engine_share; readable_share key_share; readable_share position_share;
          readable_share bound_share; writable_share digest_share;
          Forall (fun part => readable_share (part_share part)) ([randomizer; public_seed; root] ++ others);
          Forall hash_value_part [randomizer; public_seed; root];
          57 + Zlength (bound_bytes context_length others) < 2 ^ 61)
    PARAMS (engine_pointer; key; position; bound; digest)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bytes_at position_share (leaf_position height index) position;
         bound_message_at bound_share context_length others bound; data_at_ digest_share (tarray tuchar 32) digest;
         constants_in_memory gv; initial_state_in_memory gv)
  POST [ tvoid ]
    let '(randomizer, public_seed, root) := key_parts in
    let '(height, index) := place in
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bytes_at position_share (leaf_position height index) position;
         bound_message_at bound_share context_length others bound;
         bytes_at digest_share (stateful_digest_bytes (part_bytes randomizer) (part_bytes public_seed) (part_bytes root)
           height index (bound_bytes context_length others)) digest;
         constants_in_memory gv; initial_state_in_memory gv).

Definition message_digest_promises : funspecs :=
  [encode_leaf_position_spec; bound_message_init_spec; digest_parts_spec; outer_digest_spec;
   stateful_message_digest_spec].

(* The functions proved, in the same order. *)
Definition message_digest_functions : list (ident * Clight.fundef) :=
  [(_shrincs_encode_leaf_position, Internal f_shrincs_encode_leaf_position);
   (_shrincs_bound_message_init, Internal f_shrincs_bound_message_init);
   (_shrincs_digest_parts, Internal f_shrincs_digest_parts);
   (_shrincs_outer_digest, Internal f_shrincs_outer_digest);
   (_shrincs_stateful_message_digest, Internal f_shrincs_stateful_message_digest)].

Definition Gprog : funspecs :=
  message_digest_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
