/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The specification that Rocq reads (`ShrincsProofs/Export/Specification.lean`) and the one of the Rust proofs
(`ShrincsProofs/Spec`) are the same function: the words of 32 bits first, then SHA-256, then the BIP.
-/
import ShrincsProofs.Export.Specification
import ShrincsProofs.Spec.Base2bLemmas

namespace ShrincsProofs.Export

open Spec (slice fromBytes zeros base2b)
open Spec.Sha256 (Word HashWords bigEndian pieces pad)

/-! ## Words of 32 bits -/

/-- A number below `2 ^ 32` is the one its bits write. -/
theorem wordOfBits_of_its_bits (bit : Nat → Nat) (value : Nat) (small : value < 2 ^ 32)
    (same : ∀ place, place < 32 → bit place = value / 2 ^ place % 2) : wordOfBits bit = value := by
  have after_some : ∀ steps, steps ≤ 32 →
      (List.range steps).foldl (fun value step => 2 * value + bit (31 - step)) 0 = value / 2 ^ (32 - steps) := by
    intro steps
    induction steps with
    | zero => exact fun _ => (Nat.div_eq_of_lt small).symm
    | succ steps induction_hypothesis =>
      intro enough
      have next : 32 - steps = (31 - steps) + 1 := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, induction_hypothesis (by omega), same _ (by omega), next, Nat.pow_succ,
        ← Nat.div_div_eq_div_mul, show 32 - (steps + 1) = 31 - steps by omega]
      omega
  rw [wordOfBits, after_some 32 (Nat.le_refl 32), Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem bitOf_is_testBit (value place : Nat) : bitOf value place = (value.testBit place).toNat :=
  (Nat.toNat_testBit value place).symm

/-- A word is the one whose bits are given. -/
theorem wordOfBits_is_word (bit : Nat → Nat) (word : Word)
    (same : ∀ place, place < 32 → bit place = (word.getLsbD place).toNat) : wordOfBits bit = word.toNat := by
  refine wordOfBits_of_its_bits bit word.toNat word.isLt fun place inside => ?_
  rw [same place inside, ← BitVec.testBit_toNat, Nat.toNat_testBit]

theorem xorWords_is_xor (x y : Word) : xorWords x.toNat y.toNat = (x ^^^ y).toNat := by
  refine wordOfBits_is_word _ _ fun place _ => ?_
  rw [bitOf_is_testBit, bitOf_is_testBit, BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_xor]
  cases x.getLsbD place <;> cases y.getLsbD place <;> rfl

theorem andWords_is_and (x y : Word) : andWords x.toNat y.toNat = (x &&& y).toNat := by
  refine wordOfBits_is_word _ _ fun place _ => ?_
  rw [bitOf_is_testBit, bitOf_is_testBit, BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_and]
  cases x.getLsbD place <;> cases y.getLsbD place <;> rfl

theorem notWord_is_not (x : Word) : notWord x.toNat = (~~~x).toNat := by
  refine wordOfBits_is_word _ _ fun place inside => ?_
  rw [bitOf_is_testBit, BitVec.testBit_toNat, BitVec.getLsbD_not]
  cases x.getLsbD place <;> simp [inside]

theorem rotateRight_is_rotation (x : Word) (count : Nat) (small : count < 32) :
    rotateRight x.toNat count = (x.rotateRight count).toNat := by
  refine wordOfBits_is_word _ _ fun place inside => ?_
  rw [bitOf_is_testBit, BitVec.testBit_toNat, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt small]
  split
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [show (place + count) % 32 = place - (32 - count) by omega]
    simp [inside]

theorem shiftRight_is_shift (x : Word) (count : Nat) : shiftRight x.toNat count = (x >>> count).toNat := by
  rw [shiftRight, Nat.mod_eq_of_lt x.isLt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem addWords_is_add (x y : Word) : addWords x.toNat y.toNat = (x + y).toNat := (BitVec.toNat_add x y).symm

/-! ## SHA-256 -/

theorem choose_same (x y z : Word) : choose x.toNat y.toNat z.toNat = (Spec.Sha256.choose x y z).toNat := by
  simp only [choose, Spec.Sha256.choose, notWord_is_not, andWords_is_and, xorWords_is_xor]

theorem majority_same (x y z : Word) : majority x.toNat y.toNat z.toNat = (Spec.Sha256.majority x y z).toNat := by
  simp only [majority, Spec.Sha256.majority, andWords_is_and, xorWords_is_xor]

theorem bigSigma0_same (x : Word) : bigSigma0 x.toNat = (Spec.Sha256.bigSigma0 x).toNat := by
  rw [bigSigma0, Spec.Sha256.bigSigma0, rotateRight_is_rotation x 2 (by decide), rotateRight_is_rotation x 13 (by decide),
    rotateRight_is_rotation x 22 (by decide), xorWords_is_xor, xorWords_is_xor]

theorem bigSigma1_same (x : Word) : bigSigma1 x.toNat = (Spec.Sha256.bigSigma1 x).toNat := by
  rw [bigSigma1, Spec.Sha256.bigSigma1, rotateRight_is_rotation x 6 (by decide), rotateRight_is_rotation x 11 (by decide),
    rotateRight_is_rotation x 25 (by decide), xorWords_is_xor, xorWords_is_xor]

theorem smallSigma0_same (x : Word) : smallSigma0 x.toNat = (Spec.Sha256.smallSigma0 x).toNat := by
  rw [smallSigma0, Spec.Sha256.smallSigma0, rotateRight_is_rotation x 7 (by decide),
    rotateRight_is_rotation x 18 (by decide), shiftRight_is_shift, xorWords_is_xor, xorWords_is_xor]

theorem smallSigma1_same (x : Word) : smallSigma1 x.toNat = (Spec.Sha256.smallSigma1 x).toNat := by
  rw [smallSigma1, Spec.Sha256.smallSigma1, rotateRight_is_rotation x 17 (by decide),
    rotateRight_is_rotation x 19 (by decide), shiftRight_is_shift, xorWords_is_xor, xorWords_is_xor]

/-- The words of a list, as numbers. -/
def numbersOf (words : List Word) : List Nat := words.map BitVec.toNat

theorem roundConstants_same : roundConstants = numbersOf Spec.Sha256.roundConstants := by decide

/-- A hash value, as numbers. -/
def wordsOf (hash : HashWords) : Words :=
  ⟨hash.a.toNat, hash.b.toNat, hash.c.toNat, hash.d.toNat, hash.e.toNat, hash.f.toNat, hash.g.toNat, hash.h.toNat⟩

theorem initialHash_same : initialHash = wordsOf Spec.Sha256.initialHash := by
  simp only [initialHash, wordsOf, Spec.Sha256.initialHash]
  congr 1

theorem wordAt_is_getD (values : List Nat) (place : Nat) : wordAt values place = values.getD place 0 := by
  rw [wordAt, Spec.byteAt_eq_getD, List.getD_eq_getElem?_getD]

theorem wordAt_same (words : List Word) (place : Nat) : wordAt (numbersOf words) place = (words.getD place 0).toNat := by
  rw [wordAt_is_getD, numbersOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases words[place]? <;> rfl

theorem nextScheduleWord_same (words : List Word) :
    nextScheduleWord (numbersOf words) = (Spec.Sha256.nextScheduleWord words).toNat := by
  have same_length : (numbersOf words).length = words.length := List.length_map _
  simp only [nextScheduleWord, Spec.Sha256.nextScheduleWord, same_length, wordAt_same, smallSigma0_same, smallSigma1_same,
    addWords_is_add]

theorem schedule_same (words : List Word) (count : Nat) :
    schedule (numbersOf words) count = numbersOf (Spec.Sha256.schedule words count) := by
  induction count with
  | zero => rfl
  | succ count induction_hypothesis =>
    rw [schedule, induction_hypothesis, nextScheduleWord_same, Spec.Sha256.schedule]
    simp [numbersOf]

theorem round_same (hash : HashWords) (constant word : Word) :
    round (wordsOf hash) constant.toNat word.toNat = wordsOf (Spec.Sha256.round hash constant word) := by
  simp only [round, firstSum, wordsOf, Spec.Sha256.round, bigSigma0_same, bigSigma1_same, choose_same, majority_same,
    addWords_is_add]

theorem rounds_same (constants words : List Word) (hash : HashWords) :
    rounds (wordsOf hash) (numbersOf constants) (numbersOf words)
      = wordsOf ((constants.zip words).foldl (fun hash (constant, word) => Spec.Sha256.round hash constant word) hash) := by
  induction constants generalizing words hash with
  | nil => cases words <;> rfl
  | cons constant constants induction_hypothesis =>
    cases words with
    | nil => rfl
    | cons word words =>
      change rounds (round (wordsOf hash) constant.toNat word.toNat) (numbersOf constants) (numbersOf words) = _
      rw [round_same, induction_hypothesis]
      rfl

theorem compress_same (hash : HashWords) (blockWords : List Word) :
    compress (wordsOf hash) (numbersOf blockWords) = wordsOf (Spec.Sha256.compress hash blockWords) := by
  rw [compress, schedule_same, roundConstants_same, rounds_same, Spec.Sha256.compress, Spec.Sha256.rounds]
  simp only [addHashes, wordsOf, addWords_is_add]

theorem wordOfBytes_same (bytes : List Nat) : wordOfBytes bytes = (Spec.Sha256.wordOfBytes bytes).toNat := rfl

theorem hashBlocks_same (start : HashWords) (padded : List Nat) :
    hashBlocks (wordsOf start) padded = wordsOf (Spec.Sha256.hashBlocks start padded) := by
  rw [hashBlocks, Spec.Sha256.hashBlocks]
  generalize pieces 64 padded (padded.length / 64) = blocks
  induction blocks generalizing start with
  | nil => rfl
  | cons block blocks induction_hypothesis =>
    have words_same : (pieces 4 block 16).map wordOfBytes = numbersOf (Spec.Sha256.blockWords block) := by
      rw [Spec.Sha256.blockWords, numbersOf, List.map_map]
      rfl
    rw [List.foldl_cons, List.foldl_cons, words_same, compress_same, induction_hypothesis]

theorem digestBytes_same (hash : HashWords) : digestBytes (wordsOf hash) = Spec.Sha256.digestBytes hash := by
  simp [digestBytes, Spec.Sha256.digestBytes, wordsOf, List.flatMap]

theorem sha256_same (message : List Nat) : sha256 message = Spec.Sha256.sha256 message := by
  rw [sha256, initialHash_same, hashBlocks_same, digestBytes_same, Spec.Sha256.sha256]

/-! ## Tests, as Booleans -/

theorem sameBytes_is_equality (left right : List Nat) : sameBytes left right = (left == right) := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons first others induction_hypothesis =>
    cases right with
    | nil => rfl
    | cons first' others' => rw [sameBytes, induction_hypothesis]; rfl

theorem beq_of_different (first second : Nat) (different : first ≠ second) : Nat.beq first second = false := by
  cases same : Nat.beq first second with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true same) different

/-! ## The hashes of the BIP -/

theorem tweakableHash_same (pkSeed address input : List Nat) :
    tweakableHash pkSeed address input = Spec.tweakableHash pkSeed address input := by
  rw [tweakableHash, sha256_same, Spec.tweakableHash]

theorem grindHash_same (pkSeed address digest : List Nat) (counter : Nat) :
    grindHash pkSeed address digest counter = Spec.grindHash pkSeed address digest counter := by
  rw [grindHash, sha256_same, Spec.grindHash]

theorem statefulMessageDigest_same (randomizer pkSeed sfRoot : List Nat) (leafHeight leafIndex : Nat)
    (message : List Nat) : statefulMessageDigest randomizer pkSeed sfRoot leafHeight leafIndex message
      = Spec.statefulMessageDigest randomizer pkSeed sfRoot leafHeight leafIndex message := by
  rw [statefulMessageDigest, sha256_same, sha256_same, Spec.statefulMessageDigest]

theorem statelessMessageDigest_same (randomizer pkSeed slRoot message : List Nat) :
    statelessMessageDigest randomizer pkSeed slRoot message
      = Spec.statelessMessageDigest randomizer pkSeed slRoot message := by
  rw [statelessMessageDigest, sha256_same, sha256_same, Spec.statelessMessageDigest]

/-! ## The parts both paths share -/

theorem slice_of_slice (bytes : List Nat) (first last start stop : Nat) (inside : first + stop ≤ last) :
    slice (slice bytes first last) start stop = slice bytes (first + start) (first + stop) := by
  rw [slice, slice, slice, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

theorem slice_of_drop (bytes : List Nat) (first start stop : Nat) :
    slice (bytes.drop first) start stop = slice bytes (first + start) (first + stop) := by
  rw [slice, slice, List.drop_drop, Nat.add_sub_add_left]

theorem orderedChildren_same (nodeIndex : Nat) (node sibling : List Nat) :
    orderedChildren nodeIndex node sibling = Spec.orderedChildren nodeIndex node sibling := by
  unfold orderedChildren Spec.orderedChildren
  by_cases even : nodeIndex % 2 = 0
  · rw [ite_eq_left even, even]
    rfl
  · rw [ite_eq_right even, beq_of_different _ _ even]
    rfl

/-- A chain of the BIP, whatever the addresses of its steps. -/
theorem walkChain_is_a_loop (pkSeed : List Nat) (addressOf : Nat → List Nat) (value : List Nat) (start stop : Nat) :
    walkChain pkSeed addressOf value start stop = (List.range' start (stop - start)).foldl
      (fun value step => Spec.tweakableHash pkSeed (addressOf step) value) value := by
  rw [walkChain, List.range'_eq_map_range, List.foldl_map]
  simp only [tweakableHash_same]

theorem climbPath_is_a_loop (pkSeed : List Nat) (addressOf : Nat → List Nat) (index : Nat) (path leaf : List Nat)
    (height : Nat) : climbPath pkSeed addressOf index path leaf height = (List.range height).foldl (fun node level =>
      Spec.tweakableHash pkSeed (addressOf level) (Spec.orderedChildren (index / 2 ^ level) node
        (slice path (level * 16) ((level + 1) * 16)))) leaf := by
  simp only [climbPath, tweakableHash_same, orderedChildren_same, valueAt]

/-! ## The path without state -/

theorem wotsTwPublicKey_same (chainValues message pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) :
    wotsTwPublicKey chainValues message pkSeed layer treeAddress keypairIndex
      = Spec.wotsTwPublicKeyFromSignature chainValues message pkSeed layer treeAddress keypairIndex := by
  simp only [wotsTwPublicKey, tweakableHash_same, walkChain_is_a_loop, wordAt_is_getD, valueAt]
  rfl

theorem xmssPublicKey_same (keypairIndex : Nat) (signature message pkSeed : List Nat) (layer treeAddress : Nat) :
    xmssPublicKey keypairIndex signature message pkSeed layer treeAddress
      = Spec.xmssPublicKeyFromSignature keypairIndex signature message pkSeed layer treeAddress := by
  rw [xmssPublicKey, climbPath_is_a_loop, wotsTwPublicKey_same]
  rfl

theorem hypertreeRoot_same (signature pkSeed : List Nat) (count layer : Nat) (message : List Nat)
    (treeIndex leafIndex : Nat) : hypertreeRoot signature pkSeed count layer message treeIndex leafIndex
      = Spec.hypertreeRoot signature pkSeed count layer message treeIndex leafIndex := by
  induction count generalizing layer message treeIndex leafIndex with
  | zero => rfl
  | succ count induction_hypothesis =>
    rw [hypertreeRoot, xmssPublicKey_same, induction_hypothesis]
    rfl

theorem forsTreeRoot_same (treeSignature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex : Nat) :
    forsTreeRoot treeSignature pkSeed layer treeAddress keypairIndex treeIndex
      = Spec.forsTreeRoot treeSignature pkSeed layer treeAddress keypairIndex treeIndex := by
  have node_place : ∀ level, slice (treeSignature.drop 16) (level * 16) ((level + 1) * 16)
      = slice treeSignature (16 * (level + 1)) (16 * (level + 1) + 16) := fun level => by
    rw [slice_of_drop]
    congr 1 <;> omega
  rw [forsTreeRoot, climbPath_is_a_loop, tweakableHash_same]
  simp only [node_place]
  rfl

theorem forsPublicKey_same (signature messageDigest pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) :
    forsPublicKey signature messageDigest pkSeed layer treeAddress keypairIndex
      = Spec.forsPublicKeyFromSignature signature messageDigest pkSeed layer treeAddress keypairIndex := by
  simp only [forsPublicKey, tweakableHash_same, forsTreeRoot_same, wordAt_is_getD]
  rfl

theorem verifyStateless_same (message signature context pkSeed slRoot : List Nat) :
    verifyStateless message signature context pkSeed slRoot
      = Spec.slhDsaVerify message signature context pkSeed slRoot := by
  unfold verifyStateless Spec.slhDsaVerify
  simp only [statelessMessageDigest_same, forsPublicKey_same, hypertreeRoot_same, sameBytes_is_equality]
  by_cases right_length : signature.length = Spec.slhDsaSignatureSize
  · rw [ite_eq_right (not_not_intro right_length), right_length]
    rfl
  · rw [ite_eq_left right_length, beq_of_different signature.length 5776 right_length]
    rfl

/-! ## The path with state -/

theorem wotsCPublicKey_same (signature indexes pkSeed : List Nat) (nodeHeight nodeIndex : Nat) :
    wotsCPublicKey (slice signature 2 514) indexes pkSeed nodeHeight nodeIndex
      = Spec.tweakableHash pkSeed (Spec.wotsCPublicKeyAddress nodeHeight nodeIndex)
          ((List.range Spec.wotsCChains).map fun chain =>
            Spec.wotsCChainIter (slice (slice signature 0 514) (2 + chain * 16) (2 + (chain + 1) * 16)) (indexes.getD chain 0)
              Spec.chainLastIndex pkSeed nodeHeight nodeIndex chain).flatten := by
  rw [wotsCPublicKey, tweakableHash_same]
  congr 2
  apply List.map_congr_left
  intro chain member
  have inside : chain < 32 := List.mem_range.mp member
  rw [walkChain_is_a_loop, valueAt, slice_of_slice _ _ _ _ _ (by omega), slice_of_slice _ _ _ _ _ (by omega),
    wordAt_is_getD, Nat.zero_add, Nat.zero_add]
  rfl

theorem fxmssClimb_same (pkSeed : List Nat) (leafHeight leafIndex : Nat) (path leaf : List Nat) (height : Nat) :
    climbPath pkSeed (fun level => Spec.fxmssTreeAddress (leafHeight + level + 1) (leafIndex / 2 ^ level / 2)) leafIndex
      path leaf height = Spec.fxmssClimb pkSeed leafHeight leafIndex path leaf height := by
  rw [climbPath_is_a_loop, Spec.fxmssClimb]
  congr 1
  funext node level
  unfold Spec.fxmssParent Spec.orderedChildren
  dsimp only
  split <;> rfl

theorem leadsToStatefulRoot_same (leafIndex leafHeight : Nat) (signature messageDigest pkSeed root : List Nat) :
    leadsToStatefulRoot leafIndex leafHeight signature messageDigest pkSeed root
      = (Spec.fxmssPublicKeyFromSignature leafIndex leafHeight signature messageDigest pkSeed == some root) := by
  have counter_place : slice (slice signature 0 514) 0 2 = slice signature 0 2 :=
    slice_of_slice signature 0 514 0 2 (by omega)
  unfold leadsToStatefulRoot Spec.fxmssPublicKeyFromSignature Spec.wotsCPublicKeyFromSignature Spec.wotsCMapDigest
    Spec.wotsCConstantSumIndexes
  simp only [wotsCIndexes, grindHash_same, wotsCPublicKey_same, fxmssClimb_same, sameBytes_is_equality, counter_place]
  by_cases right_sum : Spec.indexSum (base2b (Spec.grindHash pkSeed (Spec.wotsCGrindAddress leafHeight leafIndex)
      messageDigest (fromBytes (slice signature 0 2))) 4 32) = 240
  · rw [ite_eq_left (show Spec.indexSum (base2b _ Spec.chainBits Spec.wotsCChains) = Spec.wotsCConstantSum from right_sum),
      right_sum]
    rfl
  · rw [ite_eq_right (show ¬ Spec.indexSum (base2b _ Spec.chainBits Spec.wotsCChains) = Spec.wotsCConstantSum
      from right_sum), beq_of_different _ _ right_sum]
    rfl

theorem leafIndexSize_same (leafDepth : Nat) : leafIndexSize leafDepth = Spec.leafIndexSize leafDepth := by
  unfold leafIndexSize Spec.leafIndexSize
  cases low : Nat.ble leafDepth 32 with
  | true => rw [Nat.min_eq_left (Nat.le_of_ble_eq_true low)]; rfl
  | false => rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by simp [low]))))]; rfl

/-- The lengths and the leaf index are allowed exactly when none of the refusals of the BIP applies. -/
theorem isWellFormed_iff (signature : List Nat) (leafDepth : Nat) : isWellFormed signature leafDepth = true ↔
    548 ≤ signature.length ∧ signature.length ≤ 4615 ∧
      ¬ (leafDepth < 32 ∧ 2 ^ leafDepth ≤ fromBytes (slice signature 17 (17 + Spec.leafIndexSize leafDepth))) ∧
      (signature.drop (17 + Spec.leafIndexSize leafDepth)).length = 514 + leafDepth * 16 := by
  rw [isWellFormed, leafIndexSize_same]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  omega

theorem verifyStateful_same (message signature context pkSeed slRoot sfRoot : List Nat) :
    verifyStateful message signature context pkSeed slRoot sfRoot
      = Spec.verifyStateful message signature context pkSeed slRoot sfRoot := by
  unfold verifyStateful Spec.verifyStateful
  simp only [leafIndexSize_same, leadsToStatefulRoot_same, statefulMessageDigest_same, wordAt_is_getD]
  have formed := isWellFormed_iff signature (255 - signature.getD 0 0)
  by_cases lengths_refused : signature.length < 548 ∨ 4615 < signature.length
  · rw [show isWellFormed signature (255 - signature.getD 0 0) = false from
      Bool.eq_false_iff.mpr fun allowed => by have := formed.mp allowed; omega]
    exact (ite_eq_left lengths_refused).symm
  refine Eq.trans ?_ (ite_eq_right lengths_refused).symm
  by_cases index_refused : 255 - signature.getD 0 0 < 32 ∧ 2 ^ (255 - signature.getD 0 0)
      ≤ fromBytes (slice signature 17 (17 + Spec.leafIndexSize (255 - signature.getD 0 0)))
  · rw [show isWellFormed signature (255 - signature.getD 0 0) = false from
      Bool.eq_false_iff.mpr fun allowed => (formed.mp allowed).2.2.1 index_refused]
    exact (ite_eq_left index_refused).symm
  refine Eq.trans ?_ (ite_eq_right index_refused).symm
  by_cases tree_part_fits : (signature.drop (17 + Spec.leafIndexSize (255 - signature.getD 0 0))).length
      = 514 + (255 - signature.getD 0 0) * 16
  · rw [formed.mpr ⟨by omega, by omega, index_refused, tree_part_fits⟩]
    exact (ite_eq_right (not_not_intro tree_part_fits)).symm
  · rw [show isWellFormed signature (255 - signature.getD 0 0) = false from
      Bool.eq_false_iff.mpr fun allowed => tree_part_fits (formed.mp allowed).2.2.2]
    exact (ite_eq_left tree_part_fits).symm

/-! ## The verification -/

/-- **Rocq reads the function that the proofs of the Rust speak of**: for every list given as a message, a signature, a
context and a public key, both texts of `shrincs_verify` answer the same. -/
theorem shrincsVerify_same (message signature context publicKey : List Nat) :
    shrincsVerify message signature context publicKey = Spec.shrincsVerify message signature context publicKey := by
  unfold shrincsVerify Spec.shrincsVerify
  by_cases context_fits : 255 < context.length
  · rw [ite_eq_left context_fits, show Nat.ble context.length 255 = false from by
      cases fits : Nat.ble context.length 255 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true fits) (Nat.not_le_of_lt context_fits)]
    rfl
  rw [ite_eq_right context_fits, Nat.ble_eq_true_of_le (Nat.le_of_not_lt context_fits)]
  by_cases key_fits : publicKey.length = 48
  · rw [ite_eq_right (not_not_intro key_fits), key_fits]
    cases signature with
    | nil => rfl
    | cons indicator rest =>
      by_cases stateless : indicator = Spec.fxmssHeight
      · subst stateless
        exact verifyStateless_same _ _ _ _ _
      · simp only [ite_eq_right stateless, beq_of_different indicator 255 stateless]
        exact verifyStateful_same _ _ _ _ _ _
  · rw [ite_eq_left key_fits, beq_of_different _ _ key_fits]
    rfl

end ShrincsProofs.Export
