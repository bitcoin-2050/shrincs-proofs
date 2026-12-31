/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The specification of `ShrincsProofs/Spec`, written so that Rocq's kernel can read it: natural numbers and lists only,
no large literal, no word type, every test a Boolean. `ShrincsProofs/Export/Same.lean` proves that it is the same
function; `c/import` reads it in Rocq and proves that the text the C is proved against is the same function too.

A match on two lists writes each of its ends: Lean compiles a `_` for several of them with `Nat.land`, defined by
well-founded recursion, which Rocq only reads with the check of universes switched off.
-/
import ShrincsProofs.Spec.Verify

namespace ShrincsProofs.Export

open Spec (slice fromBytes zeros base2b)
open Spec.Sha256 (bigEndian pieces pad)

/-! ## Words of 32 bits, as numbers below `2 ^ 32` -/

/-- Bit `place` of a number, zero the least significant. -/
def bitOf (value place : Nat) : Nat := value / 2 ^ place % 2

/-- The number of 32 bits whose bit at each place is given. -/
def wordOfBits (bit : Nat → Nat) : Nat :=
  (List.range 32).foldl (fun value step => 2 * value + bit (31 - step)) 0

def xorWords (x y : Nat) : Nat := wordOfBits fun place => (bitOf x place + bitOf y place) % 2
def andWords (x y : Nat) : Nat := wordOfBits fun place => bitOf x place * bitOf y place
def notWord (x : Nat) : Nat := wordOfBits fun place => 1 - bitOf x place
def rotateRight (x count : Nat) : Nat := wordOfBits fun place => bitOf x ((place + count) % 32)
def shiftRight (x count : Nat) : Nat := x % 2 ^ 32 / 2 ^ count
def addWords (x y : Nat) : Nat := (x + y) % 2 ^ 32

/-! ## SHA-256 -/

def choose (x y z : Nat) : Nat := xorWords (andWords x y) (andWords (notWord x) z)
def majority (x y z : Nat) : Nat := xorWords (xorWords (andWords x y) (andWords x z)) (andWords y z)
def bigSigma0 (x : Nat) : Nat := xorWords (xorWords (rotateRight x 2) (rotateRight x 13)) (rotateRight x 22)
def bigSigma1 (x : Nat) : Nat := xorWords (xorWords (rotateRight x 6) (rotateRight x 11)) (rotateRight x 25)
def smallSigma0 (x : Nat) : Nat := xorWords (xorWords (rotateRight x 7) (rotateRight x 18)) (shiftRight x 3)
def smallSigma1 (x : Nat) : Nat := xorWords (xorWords (rotateRight x 17) (rotateRight x 19)) (shiftRight x 10)

/-- The number that hexadecimal digits write. -/
def hexNumber (digits : List Nat) : Nat := digits.foldl (fun value digit => 16 * value + digit) 0

/-- The round constants, digit by digit. -/
def roundConstants : List Nat := [
  [4, 2, 8, 10, 2, 15, 9, 8], [7, 1, 3, 7, 4, 4, 9, 1], [11, 5, 12, 0, 15, 11, 12, 15], [14, 9, 11, 5, 13, 11, 10, 5],
  [3, 9, 5, 6, 12, 2, 5, 11], [5, 9, 15, 1, 1, 1, 15, 1], [9, 2, 3, 15, 8, 2, 10, 4], [10, 11, 1, 12, 5, 14, 13, 5],
  [13, 8, 0, 7, 10, 10, 9, 8], [1, 2, 8, 3, 5, 11, 0, 1], [2, 4, 3, 1, 8, 5, 11, 14], [5, 5, 0, 12, 7, 13, 12, 3],
  [7, 2, 11, 14, 5, 13, 7, 4], [8, 0, 13, 14, 11, 1, 15, 14], [9, 11, 13, 12, 0, 6, 10, 7], [12, 1, 9, 11, 15, 1, 7, 4],
  [14, 4, 9, 11, 6, 9, 12, 1], [14, 15, 11, 14, 4, 7, 8, 6], [0, 15, 12, 1, 9, 13, 12, 6], [2, 4, 0, 12, 10, 1, 12, 12],
  [2, 13, 14, 9, 2, 12, 6, 15], [4, 10, 7, 4, 8, 4, 10, 10], [5, 12, 11, 0, 10, 9, 13, 12], [7, 6, 15, 9, 8, 8, 13, 10],
  [9, 8, 3, 14, 5, 1, 5, 2], [10, 8, 3, 1, 12, 6, 6, 13], [11, 0, 0, 3, 2, 7, 12, 8], [11, 15, 5, 9, 7, 15, 12, 7],
  [12, 6, 14, 0, 0, 11, 15, 3], [13, 5, 10, 7, 9, 1, 4, 7], [0, 6, 12, 10, 6, 3, 5, 1], [1, 4, 2, 9, 2, 9, 6, 7],
  [2, 7, 11, 7, 0, 10, 8, 5], [2, 14, 1, 11, 2, 1, 3, 8], [4, 13, 2, 12, 6, 13, 15, 12], [5, 3, 3, 8, 0, 13, 1, 3],
  [6, 5, 0, 10, 7, 3, 5, 4], [7, 6, 6, 10, 0, 10, 11, 11], [8, 1, 12, 2, 12, 9, 2, 14], [9, 2, 7, 2, 2, 12, 8, 5],
  [10, 2, 11, 15, 14, 8, 10, 1], [10, 8, 1, 10, 6, 6, 4, 11], [12, 2, 4, 11, 8, 11, 7, 0], [12, 7, 6, 12, 5, 1, 10, 3],
  [13, 1, 9, 2, 14, 8, 1, 9], [13, 6, 9, 9, 0, 6, 2, 4], [15, 4, 0, 14, 3, 5, 8, 5], [1, 0, 6, 10, 10, 0, 7, 0],
  [1, 9, 10, 4, 12, 1, 1, 6], [1, 14, 3, 7, 6, 12, 0, 8], [2, 7, 4, 8, 7, 7, 4, 12], [3, 4, 11, 0, 11, 12, 11, 5],
  [3, 9, 1, 12, 0, 12, 11, 3], [4, 14, 13, 8, 10, 10, 4, 10], [5, 11, 9, 12, 12, 10, 4, 15], [6, 8, 2, 14, 6, 15, 15, 3],
  [7, 4, 8, 15, 8, 2, 14, 14], [7, 8, 10, 5, 6, 3, 6, 15], [8, 4, 12, 8, 7, 8, 1, 4], [8, 12, 12, 7, 0, 2, 0, 8],
  [9, 0, 11, 14, 15, 15, 15, 10], [10, 4, 5, 0, 6, 12, 14, 11], [11, 14, 15, 9, 10, 3, 15, 7], [12, 6, 7, 1, 7, 8, 15, 2]].map hexNumber

/-- The eight words of a hash value. -/
structure Words where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def initialHash : Words :=
  ⟨hexNumber [6, 10, 0, 9, 14, 6, 6, 7], hexNumber [11, 11, 6, 7, 10, 14, 8, 5],
   hexNumber [3, 12, 6, 14, 15, 3, 7, 2], hexNumber [10, 5, 4, 15, 15, 5, 3, 10],
   hexNumber [5, 1, 0, 14, 5, 2, 7, 15], hexNumber [9, 11, 0, 5, 6, 8, 8, 12],
   hexNumber [1, 15, 8, 3, 13, 9, 10, 11], hexNumber [5, 11, 14, 0, 12, 13, 1, 9]⟩

/-- The element at `place`, zero past the end. -/
def wordAt : List Nat → Nat → Nat := Spec.byteAt

def nextScheduleWord (schedule : List Nat) : Nat :=
  addWords (addWords (addWords (smallSigma1 (wordAt schedule (schedule.length - 2))) (wordAt schedule (schedule.length - 7)))
    (smallSigma0 (wordAt schedule (schedule.length - 15)))) (wordAt schedule (schedule.length - 16))

def schedule (blockWords : List Nat) : Nat → List Nat
  | 0 => blockWords
  | count + 1 => schedule blockWords count ++ [nextScheduleWord (schedule blockWords count)]

def firstSum (words : Words) (constant scheduleWord : Nat) : Nat :=
  addWords (addWords (addWords (addWords words.h (bigSigma1 words.e)) (choose words.e words.f words.g)) constant)
    scheduleWord

def round (words : Words) (constant scheduleWord : Nat) : Words :=
  ⟨addWords (firstSum words constant scheduleWord) (addWords (bigSigma0 words.a) (majority words.a words.b words.c)),
   words.a, words.b, words.c, addWords words.d (firstSum words constant scheduleWord), words.e, words.f, words.g⟩

/-- The rounds, as many as there are constants and words. -/
def rounds (words : Words) : List Nat → List Nat → Words
  | constant :: constants, word :: scheduleWords => rounds (round words constant word) constants scheduleWords
  | [], _ => words
  | _ :: _, [] => words

def addHashes (words hash : Words) : Words :=
  ⟨addWords words.a hash.a, addWords words.b hash.b, addWords words.c hash.c, addWords words.d hash.d,
   addWords words.e hash.e, addWords words.f hash.f, addWords words.g hash.g, addWords words.h hash.h⟩

def compress (hash : Words) (blockWords : List Nat) : Words :=
  addHashes (rounds hash roundConstants (schedule blockWords 48)) hash

def wordOfBytes (bytes : List Nat) : Nat := fromBytes bytes % 2 ^ 32

def hashBlocks (start : Words) (padded : List Nat) : Words :=
  (pieces 64 padded (padded.length / 64)).foldl
    (fun hash block => compress hash ((pieces 4 block 16).map wordOfBytes)) start

def digestBytes (hash : Words) : List Nat :=
  ([hash.a, hash.b, hash.c, hash.d, hash.e, hash.f, hash.g, hash.h].map (bigEndian 4)).flatten

def sha256 (message : List Nat) : List Nat := digestBytes (hashBlocks initialHash (pad message))

/-! ## Tests, as Booleans -/

def sameBytes : List Nat → List Nat → Bool
  | [], [] => true
  | first :: others, first' :: others' => Nat.beq first first' && sameBytes others others'
  | [], _ :: _ => false
  | _ :: _, [] => false

/-! ## The hashes of the BIP -/

def tweakableHash (pkSeed address input : List Nat) : List Nat :=
  (sha256 (pkSeed ++ zeros 48 ++ address ++ input)).take 16

def grindHash (pkSeed address digest : List Nat) (counter : Nat) : List Nat :=
  (sha256 (pkSeed ++ zeros 48 ++ address.take 10 ++ digest ++ zeros 8 ++ bigEndian 2 counter)).take 16

def statefulMessageDigest (randomizer pkSeed sfRoot : List Nat) (leafHeight leafIndex : Nat) (message : List Nat) :
    List Nat :=
  sha256 (randomizer ++ pkSeed
    ++ sha256 (randomizer ++ pkSeed ++ sfRoot ++ (bigEndian 1 leafHeight ++ bigEndian 8 leafIndex) ++ message)
    ++ (bigEndian 1 leafHeight ++ bigEndian 8 leafIndex))

def statelessMessageDigest (randomizer pkSeed slRoot message : List Nat) : List Nat :=
  sha256 (randomizer ++ pkSeed ++ sha256 (randomizer ++ pkSeed ++ slRoot ++ message) ++ zeros 4)

/-! ## The parts both paths share -/

/-- The bytes of the value at `place`, counted in values of 16 bytes. -/
def valueAt (bytes : List Nat) (place : Nat) : List Nat := slice bytes (place * 16) ((place + 1) * 16)

/-- The two children of a parent: a node of an even index is the left one. -/
def orderedChildren (nodeIndex : Nat) (node sibling : List Nat) : List Nat :=
  bif Nat.beq (nodeIndex % 2) 0 then node ++ sibling else sibling ++ node

/-- A chain walked from `start` up to `stop`, under the address that each step has. -/
def walkChain (pkSeed : List Nat) (addressOf : Nat → List Nat) (value : List Nat) (start stop : Nat) : List Nat :=
  (List.range (stop - start)).foldl (fun value step => tweakableHash pkSeed (addressOf (start + step)) value) value

/-- A path climbed from a leaf, `height` levels, under the address that the parent of each level has. -/
def climbPath (pkSeed : List Nat) (addressOf : Nat → List Nat) (index : Nat) (path leaf : List Nat) (height : Nat) :
    List Nat :=
  (List.range height).foldl (fun node level =>
    tweakableHash pkSeed (addressOf level) (orderedChildren (index / 2 ^ level) node (valueAt path level))) leaf

/-! ## The path with state -/

def wotsCIndexes (pkSeed messageDigest : List Nat) (nodeHeight nodeIndex counter : Nat) : List Nat :=
  base2b (grindHash pkSeed (Spec.wotsCGrindAddress nodeHeight nodeIndex) messageDigest counter) 4 32

def wotsCPublicKey (chainValues indexes pkSeed : List Nat) (nodeHeight nodeIndex : Nat) : List Nat :=
  tweakableHash pkSeed (Spec.wotsCPublicKeyAddress nodeHeight nodeIndex)
    ((List.range 32).map fun chain =>
      walkChain pkSeed (Spec.wotsCHashAddress nodeHeight nodeIndex chain) (valueAt chainValues chain)
        (wordAt indexes chain) 15).flatten

/-- Whether the part of a stateful signature that follows the leaf index leads to `root`. -/
def leadsToStatefulRoot (leafIndex leafHeight : Nat) (signature messageDigest pkSeed root : List Nat) : Bool :=
  let indexes := wotsCIndexes pkSeed messageDigest leafHeight leafIndex (fromBytes (slice signature 0 2))
  Nat.beq (Spec.indexSum indexes) 240 &&
    sameBytes (climbPath pkSeed (fun level => Spec.fxmssTreeAddress (leafHeight + level + 1) (leafIndex / 2 ^ level / 2))
      leafIndex (signature.drop 514) (wotsCPublicKey (slice signature 2 514) indexes pkSeed leafHeight leafIndex)
      (255 - leafHeight)) root

def leafIndexSize (leafDepth : Nat) : Nat := (bif Nat.ble leafDepth 32 then leafDepth + 7 else 39) / 8

/-- The lengths and the leaf index that the BIP asks of a stateful signature, before any hash. -/
def isWellFormed (signature : List Nat) (leafDepth : Nat) : Bool :=
  Nat.ble 548 signature.length && Nat.ble signature.length 4615
    && (Nat.ble 32 leafDepth || Nat.ble (fromBytes (slice signature 17 (17 + leafIndexSize leafDepth)) + 1) (2 ^ leafDepth))
    && Nat.beq (signature.drop (17 + leafIndexSize leafDepth)).length (514 + leafDepth * 16)

def verifyStateful (message signature context pkSeed slRoot sfRoot : List Nat) : Bool :=
  let leafHeight := wordAt signature 0
  let leafDepth := 255 - leafHeight
  let leafIndex := fromBytes (slice signature 17 (17 + leafIndexSize leafDepth))
  isWellFormed signature leafDepth &&
    leadsToStatefulRoot leafIndex leafHeight (signature.drop (17 + leafIndexSize leafDepth))
      (statefulMessageDigest (slice signature 1 17) pkSeed sfRoot leafHeight leafIndex
        (bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ slRoot ++ message)) pkSeed sfRoot

/-! ## The path without state -/

def wotsTwPublicKey (chainValues message pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) : List Nat :=
  tweakableHash pkSeed (Spec.wotsTwPublicKeyAddress layer treeAddress keypairIndex)
    ((List.range 35).map fun chain =>
      walkChain pkSeed (Spec.wotsTwHashAddress layer treeAddress keypairIndex chain) (valueAt chainValues chain)
        (wordAt (Spec.wotsTwMessageToIndexes message) chain) 15).flatten

def xmssPublicKey (keypairIndex : Nat) (signature message pkSeed : List Nat) (layer treeAddress : Nat) : List Nat :=
  climbPath pkSeed (fun level => Spec.xmssTreeAddress layer treeAddress (level + 1) (keypairIndex / 2 ^ (level + 1)))
    keypairIndex (slice signature 560 704)
    (wotsTwPublicKey (slice signature 0 560) message pkSeed layer treeAddress keypairIndex) 9

def hypertreeRoot (signature pkSeed : List Nat) : Nat → Nat → List Nat → Nat → Nat → List Nat
  | 0, _, message, _, _ => message
  | count + 1, layer, message, treeIndex, leafIndex =>
    hypertreeRoot signature pkSeed count (layer + 1)
      (xmssPublicKey leafIndex (slice signature (layer * 704) ((layer + 1) * 704)) message pkSeed layer treeIndex)
      (treeIndex / 2 ^ 9) (treeIndex % 2 ^ 9)

def forsTreeRoot (treeSignature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex : Nat) : List Nat :=
  climbPath pkSeed (fun level =>
      Spec.forsTreeAddress layer treeAddress keypairIndex (level + 1) (treeIndex / 2 ^ (level + 1)))
    treeIndex (treeSignature.drop 16)
    (tweakableHash pkSeed (Spec.forsTreeAddress layer treeAddress keypairIndex 0 treeIndex) (valueAt treeSignature 0)) 13

def forsPublicKey (signature messageDigest pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) : List Nat :=
  tweakableHash pkSeed (Spec.forsRootsAddress layer treeAddress keypairIndex)
    ((List.range 10).map fun tree =>
      forsTreeRoot (slice signature (tree * 224) ((tree + 1) * 224)) pkSeed layer treeAddress keypairIndex
        (tree * 2 ^ 13 + wordAt (base2b messageDigest 13 10) tree)).flatten

def verifyStateless (message signature context pkSeed slRoot : List Nat) : Bool :=
  Nat.beq signature.length 5776 &&
    (let digest := statelessMessageDigest (slice signature 0 16) pkSeed slRoot
        (bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ message)
     let treeIndex := fromBytes (slice digest 17 22) % 2 ^ 36
     let leafIndex := fromBytes (slice digest 22 24) % 2 ^ 9
     sameBytes (hypertreeRoot (slice signature 2256 5776) pkSeed 5 0
       (forsPublicKey (slice signature 16 2256) (slice digest 0 17) pkSeed 0 treeIndex leafIndex) treeIndex leafIndex)
       slRoot)

/-! ## The verification -/

def shrincsVerify (message signature context publicKey : List Nat) : Bool :=
  Nat.ble context.length 255 && Nat.beq publicKey.length 48 &&
    match signature with
    | [] => false
    | indicator :: rest =>
      bif Nat.beq indicator 255 then
        verifyStateless (slice publicKey 32 48 ++ message) rest context (slice publicKey 0 16) (slice publicKey 16 32)
      else
        verifyStateful message signature context (slice publicKey 0 16) (slice publicKey 16 32) (slice publicKey 32 48)

end ShrincsProofs.Export
