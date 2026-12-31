/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The stateful path of BIP 363 as its verifier walks it: a WOTS+C signature gives a public key, which is a leaf
of the FXMSS tree, and the authentication path leads from this leaf to a root ("WOTS+C", "FXMSS").
-/
import ShrincsProofs.Spec.Addresses
import ShrincsProofs.Spec.Hashes
import ShrincsProofs.Spec.Indexes

namespace ShrincsProofs.Spec

/-- `2**WOTS_C_CHAIN_BITS - 1` and `2**WOTS_TW_CHAIN_BITS - 1`: the last index of a chain. -/
def chainLastIndex : Nat := 15

/-- `FXMSS_HEIGHT`: the height of the root of the FXMSS tree. -/
def fxmssHeight : Nat := 255

/-- `wots_c_chain_iter`: from `start` up to `stop`, each step hashes the value of the step before it, under the
address of the chain with this step in it. -/
def wotsCChainIter (value : List Nat) (start stop : Nat) (pkSeed : List Nat)
    (nodeHeight nodeIndex chainIndex : Nat) : List Nat :=
  (List.range' start (stop - start)).foldl
    (fun value step => tweakableHash pkSeed (wotsCHashAddress nodeHeight nodeIndex chainIndex step) value) value

/-- `wots_c_map_digest`: the indexes a counter gives, none when their sum is not the constant sum. -/
def wotsCMapDigest (pkSeed messageDigest : List Nat) (nodeHeight nodeIndex counter : Nat) : Option (List Nat) :=
  wotsCConstantSumIndexes (grindHash pkSeed (wotsCGrindAddress nodeHeight nodeIndex) messageDigest counter)

/-- `wots_c_pubkey_from_sig`: the public key that a WOTS+C signature implies, none when its counter is refused.
The signature is the counter on two bytes, then one value of 16 bytes for each of the 32 chains. -/
def wotsCPublicKeyFromSignature (signature messageDigest pkSeed : List Nat) (nodeHeight nodeIndex : Nat) :
    Option (List Nat) :=
  (wotsCMapDigest pkSeed messageDigest nodeHeight nodeIndex (fromBytes (slice signature 0 2))).map fun indexes =>
    let chainTips := (List.range wotsCChains).map fun chain =>
      wotsCChainIter (slice signature (2 + chain * 16) (2 + (chain + 1) * 16)) (indexes.getD chain 0) chainLastIndex
        pkSeed nodeHeight nodeIndex chain
    tweakableHash pkSeed (wotsCPublicKeyAddress nodeHeight nodeIndex) chainTips.flatten

/-- One level of `fxmss_pubkey_from_sig`: the parent of `node`, the node of height `leafHeight + level` above the
leaf, and of its sibling. The left child comes first. -/
def fxmssParent (pkSeed : List Nat) (leafHeight leafIndex level : Nat) (node sibling : List Nat) : List Nat :=
  let ancestorIndex := leafIndex / 2 ^ level
  let parent := fxmssTreeAddress (leafHeight + level + 1) (ancestorIndex / 2)
  if ancestorIndex % 2 = 0 then
    tweakableHash pkSeed parent (node ++ sibling)
  else
    tweakableHash pkSeed parent (sibling ++ node)

/-- The climb of `fxmss_pubkey_from_sig`: one level for each of the `leafDepth` nodes of the path. -/
def fxmssClimb (pkSeed : List Nat) (leafHeight leafIndex : Nat) (authenticationPath leafPublicKey : List Nat)
    (leafDepth : Nat) : List Nat :=
  (List.range leafDepth).foldl (fun node level => fxmssParent pkSeed leafHeight leafIndex level node
    (slice authenticationPath (level * 16) ((level + 1) * 16))) leafPublicKey

/-- `fxmss_pubkey_from_sig`: the root that a stateful signature leads to, none when its counter is refused. -/
def fxmssPublicKeyFromSignature (leafIndex leafHeight : Nat) (signature messageDigest pkSeed : List Nat) :
    Option (List Nat) :=
  (wotsCPublicKeyFromSignature (slice signature 0 514) messageDigest pkSeed leafHeight leafIndex).map
    fun leafPublicKey =>
      fxmssClimb pkSeed leafHeight leafIndex (signature.drop 514) leafPublicKey (fxmssHeight - leafHeight)

end ShrincsProofs.Spec
