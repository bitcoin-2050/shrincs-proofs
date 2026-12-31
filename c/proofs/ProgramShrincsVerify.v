(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the public function shrincs_verify, and those of the functions it calls: whatever the bytes, the
   library accepts exactly when shrincs_verify of the BIP does. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful SpecificationVerify
  ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramMessageDigest ProgramChains
  ProgramWotsC ProgramTrees ProgramSignature ProgramVerify ProgramFors ProgramHypertree ProgramStatelessDigest
  ProgramStatelessSignature ProgramVerifyStateless.
Local Open Scope Z_scope.

Definition longest_message : Z := 2 ^ 61 - 384.

(* The first byte says the path: 255 for a signature without state, else the height of a leaf. *)
Definition height_of (signature : list byte) : Z := Byte.unsigned (Znth 0 signature).
Definition takes_stateless_path (signature : list byte) : bool := height_of signature =? 255.

(* What the BIP asks of a signature before any hash. *)
Definition is_readable (signature : list byte) : bool :=
  negb (Zlength signature =? 0) &&
  (if takes_stateless_path signature then Zlength signature =? 5777 else well_formed signature (height_of signature)).

(* The view of a signature, field by field: which path it takes, its own view, and that of the other path, which is not
   written. *)
Definition stateful_of (view : val) : val := field_address t_signature_view (DOT _stateful) view.
Definition stateless_of (view : val) : val := field_address t_signature_view (DOT _stateless) view.
Definition kind_of (signature : list byte) : Z := if takes_stateless_path signature then 1 else 0.
Definition path_view_at (view_share : share) (signature : list byte) (pointer view : val) : mpred :=
  if takes_stateless_path signature then
    (stateless_view_at view_share pointer (stateless_of view) * field_at_ view_share t_signature_view (DOT _stateful) view)%logic
  else
    (field_at_ view_share t_signature_view (DOT _stateless) view
     * data_at view_share t_stateful_signature (view_of signature (height_of signature) pointer) (stateful_of view))%logic.
Definition signature_view_at (view_share : share) (signature : list byte) (pointer view : val) : mpred :=
  (field_at view_share t_signature_view (DOT _kind) (Vint (Int.repr (kind_of signature))) view * spacer view_share 4 8 view
   * path_view_at view_share signature pointer view)%logic.

Definition decode_signature_spec : ident * funspec :=
  DECLARE _shrincs_decode_signature
  WITH view : val, detail : val, view_share : share, detail_share : share, signature : message_part
  PRE [ tptr t_signature_view, tptr tuchar, tulong, tptr t_error_detail ]
    PROP (writable_share view_share; writable_share detail_share; readable_share (part_share signature);
          Zlength (part_bytes signature) <= Int64.max_unsigned)
    PARAMS (view; part_pointer signature; Vlong (Int64.repr (Zlength (part_bytes signature))); detail)
    SEP (data_at_ view_share t_signature_view view; parts_at [signature]; data_at_ detail_share t_error_detail detail)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <-> is_readable (part_bytes signature) = true)
    RETURN (Vint status)
    SEP (if is_readable (part_bytes signature)
         then signature_view_at view_share (part_bytes signature) (part_pointer signature) view
         else data_at_ view_share t_signature_view view;
         parts_at [signature]; data_at_ detail_share t_error_detail detail).

Definition lengths_allowed (message_length context_length key_length : Z) : bool :=
  (message_length <=? longest_message) && (context_length <=? 255) && (key_length =? 48).

Definition verify_input_lengths_spec : ident * funspec :=
  DECLARE _shrincs_verify_input_lengths
  WITH message_length : Z, context_length : Z, key_length : Z, detail : val, detail_share : share
  PRE [ tulong, tulong, tulong, tptr t_error_detail ]
    PROP (writable_share detail_share; 0 <= message_length <= Int64.max_unsigned;
          0 <= context_length <= Int64.max_unsigned; 0 <= key_length <= Int64.max_unsigned)
    PARAMS (Vlong (Int64.repr message_length); Vlong (Int64.repr context_length); Vlong (Int64.repr key_length); detail)
    SEP (data_at_ detail_share t_error_detail detail)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <-> lengths_allowed message_length context_length key_length = true)
    RETURN (Vint status)
    SEP (data_at_ detail_share t_error_detail detail).

(* What the BIP says of the four inputs. *)
Definition is_valid (message signature context public_key : list byte) : bool :=
  shrincs_verify (byte_values message) (byte_values signature) (byte_values context) (byte_values public_key).

Definition four_inputs (message signature context public_key : message_part) : Prop :=
  Forall (fun part => readable_share (part_share part) /\ Zlength (part_bytes part) <= Int64.max_unsigned)
    [message; signature; context; public_key].

Definition verify_internal_spec : ident * funspec :=
  DECLARE _shrincs_verify_internal
  WITH engine : int, message : message_part, signature : message_part, context : message_part,
       public_key : message_part, verified : val, detail : val, verified_share : share, detail_share : share, gv : globals
  PRE [ tint, tptr tuchar, tulong, tptr tuchar, tulong, tptr tuchar, tulong, tptr tuchar, tulong, tptr t_verified,
        tptr t_error_detail ]
    PROP (writable_share verified_share; writable_share detail_share; four_inputs message signature context public_key)
    PARAMS (Vint engine; part_pointer message; Vlong (Int64.repr (Zlength (part_bytes message)));
            part_pointer signature; Vlong (Int64.repr (Zlength (part_bytes signature)));
            part_pointer context; Vlong (Int64.repr (Zlength (part_bytes context)));
            part_pointer public_key; Vlong (Int64.repr (Zlength (part_bytes public_key))); verified; detail)
    GLOBALS (gv)
    SEP (parts_at [message; signature; context; public_key]; data_at_ verified_share t_verified verified;
         data_at_ detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv;
         stateless_zeros_in_memory gv)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <->
          Zlength (part_bytes message) <= longest_message /\
          is_valid (part_bytes message) (part_bytes signature) (part_bytes context) (part_bytes public_key) = true)
    RETURN (Vint status)
    SEP (parts_at [message; signature; context; public_key]; data_at_ verified_share t_verified verified;
         data_at_ detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv;
         stateless_zeros_in_memory gv).

(* ---- The public function ---- *)

(* The engine of the portable code, the one these proofs read. *)
Definition portable_engine : int := Int.zero.

Definition engine_is_compiled_spec : ident * funspec :=
  DECLARE _shrincs_engine_is_compiled
  WITH engine : int
  PRE [ tint ]
    PROP () PARAMS (Vint engine) SEP ()
  POST [ tint ]
    PROP () RETURN (Vint (if Int.eq engine portable_engine then Int.one else Int.zero)) SEP ().

(* An output the caller may leave out, with a null pointer. *)
Definition optional_at (output_share : share) (type : Ctypes.type) (output : val) : mpred :=
  if Val.eq output nullval then emp else data_at_ output_share type output.

Definition detail_to_fill_spec : ident * funspec :=
  DECLARE _shrincs_detail_to_fill
  WITH detail : val, unused : val, detail_share : share
  PRE [ tptr t_error_detail, tptr t_error_detail ]
    PROP (writable_share detail_share)
    PARAMS (detail; unused)
    SEP (optional_at detail_share t_error_detail detail; data_at_ Tsh t_error_detail unused)
  POST [ tptr t_error_detail ]
    PROP ()
    RETURN (if Val.eq detail nullval then unused else detail)
    SEP (optional_at detail_share t_error_detail detail; data_at_ Tsh t_error_detail unused).

(* For every engine, every message, every context, every public key and every signature, whatever its bytes and its
   length: the answer is SHRINCS_OK, which is zero, exactly when the engine is the portable one and shrincs_verify of the
   BIP accepts. The BIP asks for a message of at most 2 ^ 61 - 384 bytes: a longer one is refused. *)
Definition shrincs_verify_spec : ident * funspec :=
  DECLARE _shrincs_verify
  WITH engine : int, message : message_part, signature : message_part, context : message_part,
       public_key : message_part, verified : val, detail : val, verified_share : share, detail_share : share, gv : globals
  PRE [ tint, tptr tuchar, tulong, tptr tuchar, tulong, tptr tuchar, tulong, tptr tuchar, tulong, tptr t_verified,
        tptr t_error_detail ]
    PROP (writable_share verified_share; writable_share detail_share; four_inputs message signature context public_key)
    PARAMS (Vint engine; part_pointer message; Vlong (Int64.repr (Zlength (part_bytes message)));
            part_pointer signature; Vlong (Int64.repr (Zlength (part_bytes signature)));
            part_pointer context; Vlong (Int64.repr (Zlength (part_bytes context)));
            part_pointer public_key; Vlong (Int64.repr (Zlength (part_bytes public_key))); verified; detail)
    GLOBALS (gv)
    SEP (parts_at [message; signature; context; public_key]; optional_at verified_share t_verified verified;
         optional_at detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv;
         stateless_zeros_in_memory gv)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <->
          engine = portable_engine /\ Zlength (part_bytes message) <= longest_message /\
          is_valid (part_bytes message) (part_bytes signature) (part_bytes context) (part_bytes public_key) = true)
    RETURN (Vint status)
    SEP (parts_at [message; signature; context; public_key]; optional_at verified_share t_verified verified;
         optional_at detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv;
         stateless_zeros_in_memory gv).

Definition shrincs_verify_promises : funspecs :=
  [decode_signature_spec; verify_input_lengths_spec; verify_internal_spec; engine_is_compiled_spec; detail_to_fill_spec;
   shrincs_verify_spec].

(* The functions proved, in the same order. *)
Definition shrincs_verify_functions : list (ident * Clight.fundef) :=
  [(_shrincs_decode_signature, Internal f_shrincs_decode_signature);
   (_shrincs_verify_input_lengths, Internal f_shrincs_verify_input_lengths);
   (_shrincs_verify_internal, Internal f_shrincs_verify_internal);
   (_shrincs_engine_is_compiled, Internal f_shrincs_engine_is_compiled);
   (_shrincs_detail_to_fill, Internal f_shrincs_detail_to_fill);
   (_shrincs_verify, Internal f_shrincs_verify)].

Definition Gprog : funspecs :=
  shrincs_verify_promises ++ verify_stateless_promises ++ stateless_signature_promises ++ verify_promises
  ++ signature_promises ++ message_digest_promises ++ tweakable_promises ++ standard_library.
