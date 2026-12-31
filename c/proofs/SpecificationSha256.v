(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* SHA-256 of FIPS 180-4 (August 2015), written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Sha256.lean). Section numbers refer to the standard. A word is one of the 32-bit
   integers of CompCert (INRIA), a message a list of bytes given as natural numbers. *)

From compcert Require Import Integers.
From Stdlib Require Import List ZArith.
Import ListNotations.

(* Section 3.1: SHA-256 works on 32-bit words; Int.add is the addition modulo 2 ^ 32. *)
Definition word := int.

(* ---- Functions (section 4.1.2) ---- *)

Definition rotate_right (x : word) (count : Z) : word := Int.ror x (Int.repr count).
Definition shift_right (x : word) (count : Z) : word := Int.shru x (Int.repr count).

(* Ch(x, y, z), (4.2). *)
Definition choose (x y z : word) : word := Int.xor (Int.and x y) (Int.and (Int.not x) z).
(* Maj(x, y, z), (4.3). *)
Definition majority (x y z : word) : word := Int.xor (Int.xor (Int.and x y) (Int.and x z)) (Int.and y z).
(* The four sigmas, (4.4) to (4.7). *)
Definition big_sigma_0 (x : word) : word :=
  Int.xor (Int.xor (rotate_right x 2) (rotate_right x 13)) (rotate_right x 22).
Definition big_sigma_1 (x : word) : word :=
  Int.xor (Int.xor (rotate_right x 6) (rotate_right x 11)) (rotate_right x 25).
Definition small_sigma_0 (x : word) : word :=
  Int.xor (Int.xor (rotate_right x 7) (rotate_right x 18)) (shift_right x 3).
Definition small_sigma_1 (x : word) : word :=
  Int.xor (Int.xor (rotate_right x 17) (rotate_right x 19)) (shift_right x 10).

(* ---- Constants (sections 4.2.2 and 5.3.3) ---- *)

(* K: the first 32 bits of the fractional parts of the cube roots of the first 64 primes. *)
Definition round_constants : list word := map Int.repr [
  0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5; 0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5;
  0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3; 0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174;
  0xe49b69c1; 0xefbe4786; 0x0fc19dc6; 0x240ca1cc; 0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
  0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7; 0xc6e00bf3; 0xd5a79147; 0x06ca6351; 0x14292967;
  0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13; 0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85;
  0xa2bfe8a1; 0xa81a664b; 0xc24b8b70; 0xc76c51a3; 0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
  0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5; 0x391c0cb3; 0x4ed8aa4a; 0x5b9cca4f; 0x682e6ff3;
  0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208; 0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2]%Z.

(* The eight words of a hash value, H0 to H7, which are also the working variables a to h. *)
Record hash_words := HashWords {
  word_a : word; word_b : word; word_c : word; word_d : word;
  word_e : word; word_f : word; word_g : word; word_h : word }.

(* H(0), section 5.3.3. *)
Definition initial_hash : hash_words :=
  HashWords (Int.repr 0x6a09e667) (Int.repr 0xbb67ae85) (Int.repr 0x3c6ef372) (Int.repr 0xa54ff53a)
            (Int.repr 0x510e527f) (Int.repr 0x9b05688c) (Int.repr 0x1f83d9ab) (Int.repr 0x5be0cd19).

(* ---- The compression of one block (section 6.2.2) ---- *)

(* Step 1: W_t for t from 16 to 63, from the words before it. *)
Definition next_schedule_word (schedule : list word) : word :=
  let t := length schedule in
  Int.add (Int.add (Int.add (small_sigma_1 (nth (t - 2) schedule Int.zero)) (nth (t - 7) schedule Int.zero))
    (small_sigma_0 (nth (t - 15) schedule Int.zero))) (nth (t - 16) schedule Int.zero).

(* The first 16 + count words of the schedule of a block, given as its 16 words. *)
Fixpoint schedule (block_words : list word) (count : nat) : list word :=
  match count with
  | 0 => block_words
  | S count => let earlier := schedule block_words count in earlier ++ [next_schedule_word earlier]
  end%nat.

(* Step 3: one round, on K_t and W_t. *)
Definition round (words : hash_words) (constant schedule_word : word) : hash_words :=
  let t1 := Int.add (Int.add (Int.add (Int.add (word_h words) (big_sigma_1 (word_e words)))
    (choose (word_e words) (word_f words) (word_g words))) constant) schedule_word in
  let t2 := Int.add (big_sigma_0 (word_a words)) (majority (word_a words) (word_b words) (word_c words)) in
  HashWords (Int.add t1 t2) (word_a words) (word_b words) (word_c words)
            (Int.add (word_d words) t1) (word_e words) (word_f words) (word_g words).

(* Steps 2 and 3: the 64 rounds. *)
Definition rounds (words : hash_words) (schedule_words : list word) : hash_words :=
  fold_left (fun words constant_and_word => round words (fst constant_and_word) (snd constant_and_word))
    (combine round_constants schedule_words) words.

(* Step 4: the hash value after the block. *)
Definition compress (hash : hash_words) (block_words : list word) : hash_words :=
  let words := rounds hash (schedule block_words 48) in
  HashWords (Int.add (word_a words) (word_a hash)) (Int.add (word_b words) (word_b hash))
            (Int.add (word_c words) (word_c hash)) (Int.add (word_d words) (word_d hash))
            (Int.add (word_e words) (word_e hash)) (Int.add (word_f words) (word_f hash))
            (Int.add (word_g words) (word_g hash)) (Int.add (word_h words) (word_h hash)).

(* ---- Bytes, words and blocks (sections 3.1, 5.1.1 and 5.2.1) ---- *)

(* The word of four bytes, the first one the most significant. *)
Definition word_of_bytes (bytes : list nat) : word :=
  Int.repr (fold_left (fun value byte => 256 * value + Z.of_nat byte)%Z bytes 0%Z).

(* `count` consecutive pieces of `size` elements. *)
Fixpoint pieces {element : Type} (size : nat) (elements : list element) (count : nat) : list (list element) :=
  match count with
  | 0 => []
  | S count => firstn size elements :: pieces size (skipn size elements) count
  end%nat.

(* The 16 words of a block of 64 bytes. *)
Definition block_words (block : list nat) : list word := map word_of_bytes (pieces 4 block 16).

(* `count` bytes of a number, the first one the most significant. *)
Definition big_endian (count : nat) (value : Z) : list nat :=
  map (fun position => Z.to_nat (value / 256 ^ Z.of_nat position mod 256)%Z) (rev (seq 0 count)).

(* Section 5.1.1: the bit 1, the fewest zeros that fill the block, then the length in bits on 64 bits. *)
Definition pad (message : list nat) : list nat :=
  message ++ [128%nat] ++ repeat 0%nat ((119 - length message mod 64) mod 64)
    ++ big_endian 8 (8 * Z.of_nat (length message)).

(* The blocks of a padded message, compressed one after the other. *)
Definition hash_blocks (start : hash_words) (padded : list nat) : hash_words :=
  fold_left (fun hash block => compress hash (block_words block))
    (pieces 64 padded (length padded / 64)) start.

(* The 32 bytes of a hash value. *)
Definition digest_bytes (hash : hash_words) : list nat :=
  flat_map (fun value => big_endian 4 (Int.unsigned value))
    [word_a hash; word_b hash; word_c hash; word_d hash; word_e hash; word_f hash; word_g hash; word_h hash].

(* SHA-256(message), section 6.2, for a message of fewer than 2 ^ 61 bytes. *)
Definition sha256 (message : list nat) : list nat := digest_bytes (hash_blocks initial_hash (pad message)).

(* ---- Examples, checked by the kernel ---- *)

(* SHA-256("abc"), the one-block example of the standard's example values. *)
Example sha256_abc : sha256 [97; 98; 99]%nat =
  [186; 120; 22; 191; 143; 1; 207; 234; 65; 65; 64; 222; 93; 174; 34; 35;
   176; 3; 97; 163; 150; 23; 122; 156; 180; 16; 255; 97; 242; 0; 21; 173]%nat.
Proof. vm_compute. reflexivity. Qed.

(* The two-block example, 56 bytes: the padding needs a second block. *)
Example sha256_two_blocks : sha256
  [97; 98; 99; 100; 98; 99; 100; 101; 99; 100; 101; 102; 100; 101; 102; 103; 101; 102; 103; 104; 102; 103; 104; 105;
   103; 104; 105; 106; 104; 105; 106; 107; 105; 106; 107; 108; 106; 107; 108; 109; 107; 108; 109; 110; 108; 109; 110;
   111; 109; 110; 111; 112; 110; 111; 112; 113]%nat =
  [36; 141; 106; 97; 210; 6; 56; 184; 229; 192; 38; 147; 12; 62; 96; 57;
   163; 60; 228; 89; 100; 255; 33; 103; 246; 236; 237; 212; 25; 219; 6; 193]%nat.
Proof. vm_compute. reflexivity. Qed.
