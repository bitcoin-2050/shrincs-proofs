(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The portable SHA-256 of the library (src/sha256_portable.h), as clightgen (CompCert, INRIA) read it, and
   the promise of each of its functions. The logic is the one of VST. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary.
From ShrincsProofsC Require Import SpecificationSha256.
Local Open Scope Z_scope.

(* The eight words of a hash value, in memory. *)
Definition stored_words (words : hash_words) : list val :=
  map Vint [word_a words; word_b words; word_c words; word_d words;
            word_e words; word_f words; word_g words; word_h words].

(* The rounds from `first` on, on their constants and the words given. *)
Definition rounds_from (first : Z) (words : hash_words) (schedule_words : list word) : hash_words :=
  fold_left (fun words constant_and_word => round words (fst constant_and_word) (snd constant_and_word))
    (combine (skipn (Z.to_nat first) round_constants) schedule_words) words.

(* `count` more words of a schedule, whatever its start. *)
Fixpoint extended (schedule_words : list word) (count : nat) : list word :=
  match count with
  | O => schedule_words
  | S count => extended (schedule_words ++ [next_schedule_word schedule_words]) count
  end.

(* The last sixteen words of a schedule. *)
Definition next_sixteen (ring : list word) : list word := skipn 16 (extended ring 16).

(* T1 and T2 of section 6.2.2, step 3. *)
Definition temporary_1 (e f g h constant_plus_word : word) : word :=
  Int.add (Int.add (Int.add h (big_sigma_1 e)) (choose e f g)) constant_plus_word.
Definition temporary_2 (a b c : word) : word := Int.add (big_sigma_0 a) (majority a b c).

(* Section 6.2.2, step 4. *)
Definition added (hash words : hash_words) : hash_words :=
  HashWords (Int.add (word_a words) (word_a hash)) (Int.add (word_b words) (word_b hash))
            (Int.add (word_c words) (word_c hash)) (Int.add (word_d words) (word_d hash))
            (Int.add (word_e words) (word_e hash)) (Int.add (word_f words) (word_f hash))
            (Int.add (word_g words) (word_g hash)) (Int.add (word_h words) (word_h hash)).

Definition constants_in_memory (gv : globals) : mpred :=
  data_at Ers (tarray tuint 64) (map Vint round_constants) (gv _SHRINCS_ROUND_CONSTANTS).

(* ---- The functions of one word ---- *)

Definition rotate_right_spec : ident * funspec :=
  DECLARE _shrincs_rotate_right
  WITH x : int, count : Z
  PRE [ tuint, tuint ]
    PROP (0 < count < 32) PARAMS (Vint x; Vint (Int.repr count)) SEP ()
  POST [ tuint ] PROP () RETURN (Vint (rotate_right x count)) SEP ().

Definition word_function_spec (name : ident) (meaning : int -> int) : ident * funspec :=
  DECLARE name
  WITH x : int
  PRE [ tuint ] PROP () PARAMS (Vint x) SEP ()
  POST [ tuint ] PROP () RETURN (Vint (meaning x)) SEP ().

Definition three_words_function_spec (name : ident) (meaning : int -> int -> int -> int) : ident * funspec :=
  DECLARE name
  WITH x : int, y : int, z : int
  PRE [ tuint, tuint, tuint ] PROP () PARAMS (Vint x; Vint y; Vint z) SEP ()
  POST [ tuint ] PROP () RETURN (Vint (meaning x y z)) SEP ().

Definition choose_spec := three_words_function_spec _shrincs_choose choose.
Definition majority_spec := three_words_function_spec _shrincs_majority majority.
Definition big_sigma_zero_spec := word_function_spec _shrincs_big_sigma_zero big_sigma_0.
Definition big_sigma_one_spec := word_function_spec _shrincs_big_sigma_one big_sigma_1.
Definition small_sigma_zero_spec := word_function_spec _shrincs_small_sigma_zero small_sigma_0.
Definition small_sigma_one_spec := word_function_spec _shrincs_small_sigma_one small_sigma_1.
Definition temporary_two_spec := three_words_function_spec _shrincs_temporary_two temporary_2.

Definition temporary_one_spec : ident * funspec :=
  DECLARE _shrincs_temporary_one
  WITH e : int, f : int, g : int, h : int, constant_plus_word : int
  PRE [ tuint, tuint, tuint, tuint, tuint ]
    PROP () PARAMS (Vint e; Vint f; Vint g; Vint h; Vint constant_plus_word) SEP ()
  POST [ tuint ] PROP () RETURN (Vint (temporary_1 e f g h constant_plus_word)) SEP ().

Definition next_word_spec : ident * funspec :=
  DECLARE _shrincs_next_word
  WITH sixteen_back : int, fifteen_back : int, seven_back : int, two_back : int
  PRE [ tuint, tuint, tuint, tuint ]
    PROP () PARAMS (Vint sixteen_back; Vint fifteen_back; Vint seven_back; Vint two_back) SEP ()
  POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.add (Int.add (Int.add (small_sigma_1 two_back) seven_back) (small_sigma_0 fifteen_back))
                    sixteen_back))
    SEP ().

(* ---- The functions of a block, of the ring and of the working variables ---- *)

Definition block_word_spec : ident * funspec :=
  DECLARE _shrincs_block_word
  WITH block_pointer : val, block_share : share, block : list byte, first_byte : Z
  PRE [ tptr t_block, tulong ]
    PROP (readable_share block_share; Zlength block = 64; 0 <= first_byte <= 60)
    PARAMS (block_pointer; Vlong (Int64.repr first_byte))
    SEP (data_at block_share t_block (map Vubyte block) block_pointer)
  POST [ tuint ]
    PROP ()
    RETURN (Vint (word_of_bytes (byte_values (sublist first_byte (first_byte + 4) block))))
    SEP (data_at block_share t_block (map Vubyte block) block_pointer).

Definition block_words_spec : ident * funspec :=
  DECLARE _shrincs_block_words
  WITH ring_pointer : val, block_pointer : val, ring_share : share, block_share : share, block : list byte
  PRE [ tptr tuint, tptr t_block ]
    PROP (writable_share ring_share; readable_share block_share; Zlength block = 64)
    PARAMS (ring_pointer; block_pointer)
    SEP (data_at_ ring_share (tarray tuint 16) ring_pointer;
         data_at block_share t_block (map Vubyte block) block_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at ring_share (tarray tuint 16) (map Vint (block_words (byte_values block))) ring_pointer;
         data_at block_share t_block (map Vubyte block) block_pointer).

Definition next_sixteen_words_spec : ident * funspec :=
  DECLARE _shrincs_next_sixteen_words
  WITH ring_pointer : val, ring_share : share, ring : list int
  PRE [ tptr tuint ]
    PROP (writable_share ring_share; Zlength ring = 16)
    PARAMS (ring_pointer)
    SEP (data_at ring_share (tarray tuint 16) (map Vint ring) ring_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at ring_share (tarray tuint 16) (map Vint (next_sixteen ring)) ring_pointer).

Definition eight_rounds_spec : ident * funspec :=
  DECLARE _shrincs_eight_rounds
  WITH working_pointer : val, ring_pointer : val, working_share : share, ring_share : share,
       words : hash_words, ring : list int, first_word : Z, first_round : Z, gv : globals
  PRE [ tptr tuint, tptr tuint, tulong, tulong ]
    PROP (writable_share working_share; readable_share ring_share; Zlength ring = 16;
          0 <= first_word <= 8; 0 <= first_round <= 56)
    PARAMS (working_pointer; ring_pointer; Vlong (Int64.repr first_word); Vlong (Int64.repr first_round))
    GLOBALS (gv)
    SEP (data_at working_share (tarray tuint 8) (stored_words words) working_pointer;
         data_at ring_share (tarray tuint 16) (map Vint ring) ring_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at working_share (tarray tuint 8)
           (stored_words (rounds_from first_round words (sublist first_word (first_word + 8) ring))) working_pointer;
         data_at ring_share (tarray tuint 16) (map Vint ring) ring_pointer; constants_in_memory gv).

Definition sixteen_rounds_spec : ident * funspec :=
  DECLARE _shrincs_sixteen_rounds
  WITH working_pointer : val, ring_pointer : val, working_share : share, ring_share : share,
       words : hash_words, ring : list int, first_round : Z, gv : globals
  PRE [ tptr tuint, tptr tuint, tulong ]
    PROP (writable_share working_share; readable_share ring_share; Zlength ring = 16; 0 <= first_round <= 48)
    PARAMS (working_pointer; ring_pointer; Vlong (Int64.repr first_round))
    GLOBALS (gv)
    SEP (data_at working_share (tarray tuint 8) (stored_words words) working_pointer;
         data_at ring_share (tarray tuint 16) (map Vint ring) ring_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at working_share (tarray tuint 8) (stored_words (rounds_from first_round words ring)) working_pointer;
         data_at ring_share (tarray tuint 16) (map Vint ring) ring_pointer; constants_in_memory gv).

Definition start_working_spec : ident * funspec :=
  DECLARE _shrincs_start_working
  WITH working_pointer : val, state_pointer : val, working_share : share, state_share : share, hash : hash_words
  PRE [ tptr tuint, tptr t_state ]
    PROP (writable_share working_share; readable_share state_share)
    PARAMS (working_pointer; state_pointer)
    SEP (data_at_ working_share (tarray tuint 8) working_pointer;
         data_at state_share t_state (stored_words hash) state_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at working_share (tarray tuint 8) (stored_words hash) working_pointer;
         data_at state_share t_state (stored_words hash) state_pointer).

Definition add_working_spec : ident * funspec :=
  DECLARE _shrincs_add_working
  WITH state_pointer : val, working_pointer : val, state_share : share, working_share : share,
       hash : hash_words, words : hash_words
  PRE [ tptr t_state, tptr tuint ]
    PROP (writable_share state_share; readable_share working_share)
    PARAMS (state_pointer; working_pointer)
    SEP (data_at state_share t_state (stored_words hash) state_pointer;
         data_at working_share (tarray tuint 8) (stored_words words) working_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at state_share t_state (stored_words (added hash words)) state_pointer;
         data_at working_share (tarray tuint 8) (stored_words words) working_pointer).

(* ---- The compression, of one block and of two ---- *)

Definition compress_block_spec : ident * funspec :=
  DECLARE _shrincs_compress_block_portable
  WITH state_pointer : val, block_pointer : val, state_share : share, block_share : share,
       hash : hash_words, block : list byte, gv : globals
  PRE [ tptr t_state, tptr t_block ]
    PROP (writable_share state_share; readable_share block_share; Zlength block = 64)
    PARAMS (state_pointer; block_pointer)
    GLOBALS (gv)
    SEP (data_at state_share t_state (stored_words hash) state_pointer;
         data_at block_share t_block (map Vubyte block) block_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at state_share t_state (stored_words (compress hash (block_words (byte_values block)))) state_pointer;
         data_at block_share t_block (map Vubyte block) block_pointer; constants_in_memory gv).

Definition sixteen_rounds_of_both_spec : ident * funspec :=
  DECLARE _shrincs_sixteen_rounds_of_both
  WITH working_a : val, working_b : val, ring_a : val, ring_b : val, share_a : share, share_b : share,
       ring_share_a : share, ring_share_b : share, words_a : hash_words, words_b : hash_words,
       schedule_a : list int, schedule_b : list int, first_round : Z, gv : globals
  PRE [ tptr tuint, tptr tuint, tptr tuint, tptr tuint, tulong ]
    PROP (writable_share share_a; writable_share share_b; readable_share ring_share_a; readable_share ring_share_b;
          Zlength schedule_a = 16; Zlength schedule_b = 16; 0 <= first_round <= 48)
    PARAMS (working_a; working_b; ring_a; ring_b; Vlong (Int64.repr first_round))
    GLOBALS (gv)
    SEP (data_at share_a (tarray tuint 8) (stored_words words_a) working_a;
         data_at share_b (tarray tuint 8) (stored_words words_b) working_b;
         data_at ring_share_a (tarray tuint 16) (map Vint schedule_a) ring_a;
         data_at ring_share_b (tarray tuint 16) (map Vint schedule_b) ring_b; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at share_a (tarray tuint 8) (stored_words (rounds_from first_round words_a schedule_a)) working_a;
         data_at share_b (tarray tuint 8) (stored_words (rounds_from first_round words_b schedule_b)) working_b;
         data_at ring_share_a (tarray tuint 16) (map Vint schedule_a) ring_a;
         data_at ring_share_b (tarray tuint 16) (map Vint schedule_b) ring_b; constants_in_memory gv).

Definition compress_two_blocks_spec : ident * funspec :=
  DECLARE _shrincs_compress_two_blocks_portable
  WITH state_a : val, state_b : val, block_pointer_a : val, block_pointer_b : val,
       share_a : share, share_b : share, block_share_a : share, block_share_b : share,
       hash_a : hash_words, hash_b : hash_words, block_a : list byte, block_b : list byte, gv : globals
  PRE [ tptr t_state, tptr t_state, tptr t_block, tptr t_block ]
    PROP (writable_share share_a; writable_share share_b; readable_share block_share_a;
          readable_share block_share_b; Zlength block_a = 64; Zlength block_b = 64)
    PARAMS (state_a; state_b; block_pointer_a; block_pointer_b)
    GLOBALS (gv)
    SEP (data_at share_a t_state (stored_words hash_a) state_a;
         data_at share_b t_state (stored_words hash_b) state_b;
         data_at block_share_a t_block (map Vubyte block_a) block_pointer_a;
         data_at block_share_b t_block (map Vubyte block_b) block_pointer_b; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at share_a t_state (stored_words (compress hash_a (block_words (byte_values block_a)))) state_a;
         data_at share_b t_state (stored_words (compress hash_b (block_words (byte_values block_b)))) state_b;
         data_at block_share_a t_block (map Vubyte block_a) block_pointer_a;
         data_at block_share_b t_block (map Vubyte block_b) block_pointer_b; constants_in_memory gv).

Definition Gprog : funspecs :=
  [rotate_right_spec; choose_spec; majority_spec; big_sigma_zero_spec;
   big_sigma_one_spec; small_sigma_zero_spec; small_sigma_one_spec; temporary_one_spec;
   temporary_two_spec; next_word_spec; block_word_spec; block_words_spec;
   next_sixteen_words_spec; eight_rounds_spec; sixteen_rounds_spec; start_working_spec;
   add_working_spec; compress_block_spec; sixteen_rounds_of_both_spec; compress_two_blocks_spec].

(* The functions proved, in the same order. *)
Definition proved_functions : list (ident * Clight.fundef) :=
  [(_shrincs_rotate_right, Internal f_shrincs_rotate_right);
   (_shrincs_choose, Internal f_shrincs_choose);
   (_shrincs_majority, Internal f_shrincs_majority);
   (_shrincs_big_sigma_zero, Internal f_shrincs_big_sigma_zero);
   (_shrincs_big_sigma_one, Internal f_shrincs_big_sigma_one);
   (_shrincs_small_sigma_zero, Internal f_shrincs_small_sigma_zero);
   (_shrincs_small_sigma_one, Internal f_shrincs_small_sigma_one);
   (_shrincs_temporary_one, Internal f_shrincs_temporary_one);
   (_shrincs_temporary_two, Internal f_shrincs_temporary_two);
   (_shrincs_next_word, Internal f_shrincs_next_word);
   (_shrincs_block_word, Internal f_shrincs_block_word);
   (_shrincs_block_words, Internal f_shrincs_block_words);
   (_shrincs_next_sixteen_words, Internal f_shrincs_next_sixteen_words);
   (_shrincs_eight_rounds, Internal f_shrincs_eight_rounds);
   (_shrincs_sixteen_rounds, Internal f_shrincs_sixteen_rounds);
   (_shrincs_start_working, Internal f_shrincs_start_working);
   (_shrincs_add_working, Internal f_shrincs_add_working);
   (_shrincs_compress_block_portable, Internal f_shrincs_compress_block_portable);
   (_shrincs_sixteen_rounds_of_both, Internal f_shrincs_sixteen_rounds_of_both);
   (_shrincs_compress_two_blocks_portable, Internal f_shrincs_compress_two_blocks_portable)].
