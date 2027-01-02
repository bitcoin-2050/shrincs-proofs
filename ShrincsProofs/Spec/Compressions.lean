/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

How many blocks SHA-256 compresses to verify a signature, the cost that BIP 363 gives in "Performance". Each line
counts the blocks of one hash of `Verify.lean`, in the order of the verification.

The first block of most of these hashes is the same, `pk_seed` and 48 zeros: a verification compresses it once. The
bounds of the BIP leave this block out, so they are one less than the numbers given here.
-/
import ShrincsProofs.Spec.Verify

namespace ShrincsProofs.Spec

/-! ## One hash -/

/-- The blocks of 64 bytes that SHA-256 compresses for a message of this length: after the message come one byte, the
fewest zeros, and the length on 8 bytes. -/
def sha256Blocks (messageLength : Nat) : Nat := (messageLength + 72) / 64

/-- The same number, read on the definition of SHA-256: `hashBlocks` compresses `padded.length / 64` blocks. -/
theorem sha256Blocks_of_the_padding (message : List Nat) :
    (Sha256.pad message).length / 64 = sha256Blocks message.length := by
  simp only [Sha256.pad, Sha256.bigEndian, sha256Blocks, List.length_append, List.length_map, List.length_reverse,
    List.length_range, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- The block `pk_seed + zeros(48)`, compressed once for the whole verification. -/
def seedBlock : Nat := 1

/-- `T_sl`, `T_sf`, `T_k`, `F` and `H`: after the block of `pk_seed`, an address of 22 bytes and the input. -/
def tweakableBlocks (inputLength : Nat) : Nat := sha256Blocks (64 + 22 + inputLength) - seedBlock

/-- `H_grind`: after the block of `pk_seed`, 10 bytes of address, a digest, 8 zeros and a counter. -/
def grindBlocks : Nat := sha256Blocks (64 + 10 + 32 + 8 + 2) - seedBlock

/-- One step of a chain, and one leaf of FORS: `F` on a value of 16 bytes. -/
def valueBlocks : Nat := tweakableBlocks 16

/-- One node of a tree: `H` on its two children. -/
def nodeBlocks : Nat := tweakableBlocks (2 * 16)

/-- The steps left in the chains whose values a signature reveals at these indexes. -/
def stepsLeft (indexes : List Nat) : Nat := (indexes.map fun index => chainLastIndex - index).sum

/-! ## A signature with state -/

/-- `H_msg_sf`: two hashes, of the randomizer, `pk_seed`, the root, 9 bytes for the leaf and the message, then of the
randomizer, `pk_seed`, the first digest and the leaf. -/
def statefulDigestBlocks (boundLength : Nat) : Nat :=
  sha256Blocks (16 + 16 + 16 + 9 + boundLength) + sha256Blocks (16 + 16 + 32 + 9)

/-- The path with state: the digest, the counter, the steps of the 32 chains, whose indexes have a constant sum, the
public key of the leaf, and one node for each level up to the root. -/
def statefulBlocks (leafDepth boundLength : Nat) : Nat :=
  statefulDigestBlocks boundLength + grindBlocks + (wotsCChains * chainLastIndex - wotsCConstantSum) * valueBlocks
    + tweakableBlocks (wotsCChains * 16) + leafDepth * nodeBlocks

/-! ## A signature without state -/

/-- `H_msg_sl`: two hashes, as for `H_msg_sf`, without a leaf, and with 4 zeros in the second. -/
def statelessDigestBlocks (boundLength : Nat) : Nat :=
  sha256Blocks (16 + 16 + 16 + boundLength) + sha256Blocks (16 + 16 + 32 + 4)

/-- FORS: ten trees of one leaf and 13 nodes, then their roots together. -/
def forsBlocks : Nat := forsTrees * (valueBlocks + forsTreeHeight * nodeBlocks) + tweakableBlocks (forsTrees * 16)

/-- One layer of the hypertree: the steps of the 35 chains, which depend on the value signed, the public key of the
leaf, and the nine nodes above it. -/
def layerBlocks (message : List Nat) : Nat :=
  stepsLeft (wotsTwMessageToIndexes message) * valueBlocks
    + tweakableBlocks ((wotsTwMessageChains + wotsTwChecksumChains) * 16) + xmssTreeHeight * nodeBlocks

/-- The layers of the hypertree, `count` of them from `layer` on, as `hypertreeRoot` walks them: each layer signs the
root of the one below. -/
def hypertreeBlocks (signature pkSeed : List Nat) : Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | count + 1, layer, message, treeIndex, leafIndex =>
    let layerSignature := slice signature (layer * xmssSignatureSize) ((layer + 1) * xmssSignatureSize)
    let root := xmssPublicKeyFromSignature leafIndex layerSignature message pkSeed layer treeIndex
    layerBlocks message + hypertreeBlocks signature pkSeed count (layer + 1) root (treeIndex / 2 ^ xmssTreeHeight)
      (treeIndex % 2 ^ xmssTreeHeight)

/-- The path without state, on what follows the first byte: the digest, FORS, and the five layers of the hypertree. The
values are those of `slhDsaVerify`. -/
def statelessBlocks (boundMessage signature pkSeed slRoot : List Nat) : Nat :=
  let digest := statelessMessageDigest (slice signature 0 16) pkSeed slRoot boundMessage
  let treeIndex := fromBytes (slice digest 17 22) % 2 ^ 36
  let leafIndex := fromBytes (slice digest 22 24) % 2 ^ xmssTreeHeight
  let forsPublicKey := forsPublicKeyFromSignature (slice signature 16 (16 + forsSignatureSize)) (slice digest 0 17)
    pkSeed 0 treeIndex leafIndex
  let hypertreeSignature := slice signature (16 + forsSignatureSize) slhDsaSignatureSize
  statelessDigestBlocks boundMessage.length + forsBlocks
    + hypertreeBlocks hypertreeSignature pkSeed hypertreeLayers 0 forsPublicKey treeIndex leafIndex

/-! ## The whole verification -/

/-- **The blocks that SHA-256 compresses while `shrincs_verify` accepts this signature.** With state, the number depends
only on the height of the leaf and on two lengths. Without state, it depends also on the values signed in the
hypertree. -/
def verificationCompressions (message signature context publicKey : List Nat) : Nat :=
  let pkSeed := slice publicKey 0 16
  let slRoot := slice publicKey 16 32
  let sfRoot := slice publicKey 32 48
  let indicator := signature.getD 0 0
  let boundStart := Sha256.bigEndian 1 0 ++ Sha256.bigEndian 1 context.length ++ context
  if indicator = fxmssHeight then
    seedBlock + statelessBlocks (boundStart ++ sfRoot ++ message) (signature.drop 1) pkSeed slRoot
  else
    seedBlock + statefulBlocks (fxmssHeight - indicator) (boundStart ++ slRoot ++ message).length

/-! ## The lengths above are those of the bytes hashed

Each theorem takes the bytes as `Hashes.lean` writes them. -/

theorem tweakableBlocks_of_the_bytes (pkSeed address input : List Nat) (seed_length : pkSeed.length = 16)
    (address_length : address.length = 22) :
    sha256Blocks (pkSeed ++ zeros 48 ++ address ++ input).length = seedBlock + tweakableBlocks input.length := by
  simp only [tweakableBlocks, sha256Blocks, seedBlock, zeros, List.length_append, List.length_replicate, seed_length,
    address_length]
  omega

theorem grindBlocks_of_the_bytes (pkSeed address digest : List Nat) (counter : Nat) (seed_length : pkSeed.length = 16)
    (address_length : address.length = 22) (digest_length : digest.length = 32) :
    sha256Blocks (pkSeed ++ zeros 48 ++ address.take 10 ++ digest ++ zeros 8 ++ Sha256.bigEndian 2 counter).length
      = seedBlock + grindBlocks := by
  simp [sha256Blocks, grindBlocks, seedBlock, zeros, Sha256.bigEndian, seed_length, address_length, digest_length]

theorem statefulDigestBlocks_of_the_bytes (randomizer pkSeed sfRoot innerDigest message : List Nat)
    (leafHeight leafIndex : Nat) (randomizer_length : randomizer.length = 16) (seed_length : pkSeed.length = 16)
    (root_length : sfRoot.length = 16) (inner_length : innerDigest.length = 32) :
    let leaf := Sha256.bigEndian 1 leafHeight ++ Sha256.bigEndian 8 leafIndex
    sha256Blocks (randomizer ++ pkSeed ++ sfRoot ++ leaf ++ message).length
        + sha256Blocks (randomizer ++ pkSeed ++ innerDigest ++ leaf).length
      = statefulDigestBlocks message.length := by
  simp [statefulDigestBlocks, Sha256.bigEndian, randomizer_length, seed_length, root_length, inner_length]
  congr 1
  omega

theorem statelessDigestBlocks_of_the_bytes (randomizer pkSeed slRoot innerDigest message : List Nat)
    (randomizer_length : randomizer.length = 16) (seed_length : pkSeed.length = 16) (root_length : slRoot.length = 16)
    (inner_length : innerDigest.length = 32) :
    sha256Blocks (randomizer ++ pkSeed ++ slRoot ++ message).length
        + sha256Blocks (randomizer ++ pkSeed ++ innerDigest ++ zeros 4).length
      = statelessDigestBlocks message.length := by
  simp [statelessDigestBlocks, zeros, randomizer_length, seed_length, root_length, inner_length]
  congr 1
  omega

/-! Examples, checked by the kernel: the bounds of the BIP, for a message of 32 bytes and no context. What the BIP
hashes with the message then has 50 bytes. -/

/-- With state: 255 at depth 1, 509 at depth 255. -/
example : statefulBlocks 1 50 = 255 ∧ statefulBlocks 255 50 = 509 := by decide

/-- Without state, apart from the steps of the chains: 242. Each of the five layers makes from 45 to 510 steps, which
gives 467 and 2792. -/
example : statelessDigestBlocks 50 + forsBlocks + 5 * (tweakableBlocks (35 * 16) + 9 * nodeBlocks) = 242
    ∧ 242 + 5 * 45 = 467 ∧ 242 + 5 * 510 = 2792 := by decide

/-- The steps of a layer that signs sixteen bytes of 255: 45, all of them in the chains of the checksum. -/
example : stepsLeft (wotsTwMessageToIndexes (List.replicate 16 255)) = 45 := by decide

/-- The steps of a layer that signs sixteen zeros: 510. -/
example : stepsLeft (wotsTwMessageToIndexes (List.replicate 16 0)) = 510 := by decide

end ShrincsProofs.Spec
