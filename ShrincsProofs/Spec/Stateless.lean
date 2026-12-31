/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The stateless path of BIP 363 as its verifier walks it: SLH-DSA of FIPS 205 with the parameters of the BIP. A
FORS signature gives a public key, which the hypertree signs, one XMSS tree on each of its five layers ("XMSS
(stateless)", "Hypertree Signing", "FORS", "SLH-DSA").
-/
import ShrincsProofs.Spec.Stateful

namespace ShrincsProofs.Spec
open Sha256 (bigEndian)

/-- `SPHX_LAYER_COUNT`. -/
def hypertreeLayers : Nat := 5
/-- `SPHX_XMSS_HEIGHT`. -/
def xmssTreeHeight : Nat := 9
/-- `SPHX_FORS_HEIGHT`. -/
def forsTreeHeight : Nat := 13
/-- `SPHX_FORS_COUNT`. -/
def forsTrees : Nat := 10
/-- `SPHX_XMSS_SIGNATURE_SIZE`: 35 values of a WOTS-TW signature and 9 nodes of a path. -/
def xmssSignatureSize : Nat := 704
/-- `FORS_SIGNATURE_SIZE`: 10 trees of one preimage and 13 nodes. -/
def forsSignatureSize : Nat := 2240
/-- `SPHX_SIGNATURE_SIZE`. -/
def slhDsaSignatureSize : Nat := 5776

/-- `wots_tw_chain_iter`. -/
def wotsTwChainIter (value : List Nat) (start stop : Nat) (pkSeed : List Nat)
    (layer treeAddress keypairIndex chainIndex : Nat) : List Nat :=
  (List.range' start (stop - start)).foldl (fun value step =>
    tweakableHash pkSeed (wotsTwHashAddress layer treeAddress keypairIndex chainIndex step) value) value

/-- `wots_tw_pubkey_from_sig`. -/
def wotsTwPublicKeyFromSignature (signature message pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) :
    List Nat :=
  let indexes := wotsTwMessageToIndexes message
  let chainTips := (List.range (wotsTwMessageChains + wotsTwChecksumChains)).map fun chain =>
    wotsTwChainIter (slice signature (chain * 16) ((chain + 1) * 16)) (indexes.getD chain 0) chainLastIndex
      pkSeed layer treeAddress keypairIndex chain
  tweakableHash pkSeed (wotsTwPublicKeyAddress layer treeAddress keypairIndex) chainTips.flatten

/-- The two children of a parent in the order `H` takes them: a node of an even index is the left one. -/
def orderedChildren (nodeIndex : Nat) (node sibling : List Nat) : List Nat :=
  if nodeIndex % 2 = 0 then node ++ sibling else sibling ++ node

/-- `xmss_pubkey_from_sig`. -/
def xmssPublicKeyFromSignature (keypairIndex : Nat) (signature message pkSeed : List Nat) (layer treeAddress : Nat) :
    List Nat :=
  let leaf := wotsTwPublicKeyFromSignature (slice signature 0 560) message pkSeed layer treeAddress keypairIndex
  let path := slice signature 560 xmssSignatureSize
  (List.range xmssTreeHeight).foldl (fun node level =>
    tweakableHash pkSeed (xmssTreeAddress layer treeAddress (level + 1) (keypairIndex / 2 ^ (level + 1)))
      (orderedChildren (keypairIndex / 2 ^ level) node (slice path (level * 16) ((level + 1) * 16)))) leaf

/-- The loop of `hypertree_verify`: the root of each layer is the message that the next one signs. The layers
from `layer` on, `count` of them. -/
def hypertreeRoot (signature pkSeed : List Nat) : Nat → Nat → List Nat → Nat → Nat → List Nat
  | 0, _, message, _, _ => message
  | count + 1, layer, message, treeIndex, leafIndex =>
    let layerSignature := slice signature (layer * xmssSignatureSize) ((layer + 1) * xmssSignatureSize)
    let root := xmssPublicKeyFromSignature leafIndex layerSignature message pkSeed layer treeIndex
    hypertreeRoot signature pkSeed count (layer + 1) root (treeIndex / 2 ^ xmssTreeHeight)
      (treeIndex % 2 ^ xmssTreeHeight)

/-- The root of one tree of `fors_pubkey_from_sig`: the revealed preimage gives the leaf of index `treeIndex`,
counted across the forest, and the path leads to the root. -/
def forsTreeRoot (treeSignature pkSeed : List Nat) (layer treeAddress keypairIndex treeIndex : Nat) : List Nat :=
  let leaf := tweakableHash pkSeed (forsTreeAddress layer treeAddress keypairIndex 0 treeIndex) (slice treeSignature 0 16)
  (List.range forsTreeHeight).foldl (fun node level =>
    tweakableHash pkSeed (forsTreeAddress layer treeAddress keypairIndex (level + 1) (treeIndex / 2 ^ (level + 1)))
      (orderedChildren (treeIndex / 2 ^ level) node
        (slice treeSignature (16 * (level + 1)) (16 * (level + 1) + 16)))) leaf

/-- `fors_pubkey_from_sig`. -/
def forsPublicKeyFromSignature (signature messageDigest pkSeed : List Nat) (layer treeAddress keypairIndex : Nat) :
    List Nat :=
  let indexes := base2b messageDigest forsTreeHeight forsTrees
  let treeSignatureSize := 16 * (forsTreeHeight + 1)
  let roots := (List.range forsTrees).map fun tree =>
    forsTreeRoot (slice signature (tree * treeSignatureSize) ((tree + 1) * treeSignatureSize)) pkSeed layer treeAddress
      keypairIndex (tree * 2 ^ forsTreeHeight + indexes.getD tree 0)
  tweakableHash pkSeed (forsRootsAddress layer treeAddress keypairIndex) roots.flatten

/-- `slh_dsa_verify`, with `slh_dsa_digest_message` and the comparison of `hypertree_verify`. -/
def slhDsaVerify (message signature context pkSeed slRoot : List Nat) : Bool :=
  if signature.length ≠ slhDsaSignatureSize then
    false
  else
    let contextualizedMessage := bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ message
    let digest := statelessMessageDigest (slice signature 0 16) pkSeed slRoot contextualizedMessage
    let treeIndex := fromBytes (slice digest 17 22) % 2 ^ 36
    let leafIndex := fromBytes (slice digest 22 24) % 2 ^ xmssTreeHeight
    let forsPublicKey := forsPublicKeyFromSignature (slice signature 16 (16 + forsSignatureSize)) (slice digest 0 17)
      pkSeed 0 treeIndex leafIndex
    let hypertreeSignature := slice signature (16 + forsSignatureSize) slhDsaSignatureSize
    hypertreeRoot hypertreeSignature pkSeed hypertreeLayers 0 forsPublicKey treeIndex leafIndex == slRoot

end ShrincsProofs.Spec
