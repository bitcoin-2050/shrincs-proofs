/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

SHA-256, as FIPS 180-4 (August 2015) writes it. Section numbers refer to it. Words are 32-bit strings
(section 2.2.1), messages are lists of bytes: SHRINCS hashes nothing else.
-/

namespace ShrincsProofs.Spec.Sha256

/-- Section 3.1: SHA-256 works on 32-bit words; `+` is the addition modulo `2 ^ 32`. -/
abbrev Word := BitVec 32

/-! ## Functions (section 4.1.2) -/

/-- `Ch(x, y, z)`, (4.2). -/
def choose (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
/-- `Maj(x, y, z)`, (4.3). -/
def majority (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- `Σ0(x)`, (4.4). -/
def bigSigma0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
/-- `Σ1(x)`, (4.5). -/
def bigSigma1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
/-- `σ0(x)`, (4.6). -/
def smallSigma0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
/-- `σ1(x)`, (4.7). -/
def smallSigma1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- `K`: the first 32 bits of the fractional parts of the cube roots of the first 64 primes. -/
def roundConstants : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight words of a hash value, `H0` to `H7`, which are also the working variables `a` to `h`. -/
structure HashWords where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word
deriving DecidableEq

/-- `H(0)`, section 5.3.3. -/
def initialHash : HashWords :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-! ## The compression of one block (section 6.2.2) -/

/-- Step 1: `W_t` for `t` from 16 to 63, from the words before it. -/
def nextScheduleWord (schedule : List Word) : Word :=
  let t := schedule.length
  smallSigma1 (schedule.getD (t - 2) 0) + schedule.getD (t - 7) 0
    + smallSigma0 (schedule.getD (t - 15) 0) + schedule.getD (t - 16) 0

/-- The first `16 + count` words of the schedule of a block, given as its 16 words. -/
def schedule (blockWords : List Word) : Nat → List Word
  | 0 => blockWords
  | count + 1 =>
    let earlier := schedule blockWords count
    earlier ++ [nextScheduleWord earlier]

/-- Step 3: one round, on `K_t + W_t`. -/
def round (words : HashWords) (constant scheduleWord : Word) : HashWords :=
  let t1 := words.h + bigSigma1 words.e + choose words.e words.f words.g + constant + scheduleWord
  let t2 := bigSigma0 words.a + majority words.a words.b words.c
  ⟨t1 + t2, words.a, words.b, words.c, words.d + t1, words.e, words.f, words.g⟩

/-- Steps 2 and 3: the 64 rounds. -/
def rounds (words : HashWords) (scheduleWords : List Word) : HashWords :=
  (roundConstants.zip scheduleWords).foldl (fun words (constant, word) => round words constant word) words

/-- Step 4: the hash value after the block. -/
def compress (hash : HashWords) (blockWords : List Word) : HashWords :=
  let words := rounds hash (schedule blockWords 48)
  ⟨words.a + hash.a, words.b + hash.b, words.c + hash.c, words.d + hash.d,
   words.e + hash.e, words.f + hash.f, words.g + hash.g, words.h + hash.h⟩

/-! ## Bytes, words and blocks (sections 3.1, 5.1.1 and 5.2.1) -/

/-- The word of four bytes, the first one the most significant. -/
def wordOfBytes (bytes : List Nat) : Word :=
  BitVec.ofNat 32 (bytes.foldl (fun value byte => 256 * value + byte) 0)

/-- `count` consecutive pieces of `size` elements. -/
def pieces {α : Type} (size : Nat) (elements : List α) : Nat → List (List α)
  | 0 => []
  | count + 1 => elements.take size :: pieces size (elements.drop size) count

/-- The 16 words of a block of 64 bytes. -/
def blockWords (block : List Nat) : List Word := (pieces 4 block 16).map wordOfBytes

/-- `count` bytes of a number, the first one the most significant. -/
def bigEndian (count value : Nat) : List Nat :=
  (List.range count).reverse.map fun position => value / 256 ^ position % 256

/-- Section 5.1.1: the bit 1, the fewest zeros that fill the block, then the length in bits on 64 bits. -/
def pad (message : List Nat) : List Nat :=
  message ++ [0x80] ++ List.replicate ((119 - message.length % 64) % 64) 0
    ++ bigEndian 8 (8 * message.length)

/-- The blocks of a padded message, compressed one after the other. -/
def hashBlocks (start : HashWords) (padded : List Nat) : HashWords :=
  (pieces 64 padded (padded.length / 64)).foldl (fun hash block => compress hash (blockWords block)) start

/-- The 32 bytes of a hash value. -/
def digestBytes (hash : HashWords) : List Nat :=
  [hash.a, hash.b, hash.c, hash.d, hash.e, hash.f, hash.g, hash.h].flatMap fun word => bigEndian 4 word.toNat

/-- `SHA-256(message)`, section 6.2, for a message of fewer than `2 ^ 61` bytes. -/
def sha256 (message : List Nat) : List Nat := digestBytes (hashBlocks initialHash (pad message))

/-! Examples, checked by the kernel. -/

/-- `SHA-256("abc")`, the one-block example of the standard's example values. -/
example : sha256 [0x61, 0x62, 0x63] =
    [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
     0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide +kernel

/-- The two-block example, 56 bytes: the padding needs a second block. -/
example : sha256 ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toList.map Char.toNat) =
    [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
     0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] := by
  decide +kernel

/-- The padding always fills whole blocks. -/
theorem pad_length (message : List Nat) : (pad message).length % 64 = 0 := by
  simp only [pad, bigEndian, List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.length_replicate, List.length_cons, List.length_nil]
  omega

end ShrincsProofs.Spec.Sha256
