/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The addresses of BIP 363 ("ADRS"): the 22 bytes that tell every hash from the others. A height or a layer on
one byte, an index on eight, the type on one, then three words of four bytes whose meaning depends on the
type ("ADRS Types", "ADRS Payloads"). Unused words are zero.
-/
import ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Spec
open Sha256 (bigEndian)

/-- `Address.pack` of the BIP. -/
def packAddress (height index addressType word1 word2 word3 : Nat) : List Nat :=
  bigEndian 1 height ++ bigEndian 8 index ++ bigEndian 1 addressType
    ++ bigEndian 4 word1 ++ bigEndian 4 word2 ++ bigEndian 4 word3

/-! The types of the stateless path: `height` is the layer, `index` the tree in this layer. -/

/-- `WotsTwHash`, `SL_WOTS_TW_HASH`. -/
def wotsTwHashAddress (layer treeAddress keypairIndex chainIndex hashIndex : Nat) : List Nat :=
  packAddress layer treeAddress 0 keypairIndex chainIndex hashIndex

/-- `WotsTwPk`, `SL_WOTS_TW_PK`. -/
def wotsTwPublicKeyAddress (layer treeAddress keypairIndex : Nat) : List Nat :=
  packAddress layer treeAddress 1 keypairIndex 0 0

/-- `XmssTree`, `SL_XMSS_TREE`. -/
def xmssTreeAddress (layer treeAddress treeHeight treeIndex : Nat) : List Nat :=
  packAddress layer treeAddress 2 0 treeHeight treeIndex

/-- `ForsTree`, `SL_FORS_TREE`. -/
def forsTreeAddress (layer treeAddress keypairIndex treeHeight treeIndex : Nat) : List Nat :=
  packAddress layer treeAddress 3 keypairIndex treeHeight treeIndex

/-- `ForsRoots`, `SL_FORS_ROOTS`. -/
def forsRootsAddress (layer treeAddress keypairIndex : Nat) : List Nat :=
  packAddress layer treeAddress 4 keypairIndex 0 0

/-! The types of the stateful path: `height` and `index` are those of a node of the FXMSS tree. -/

/-- `WotsCHash`, `SF_WOTS_C_HASH`. -/
def wotsCHashAddress (height index chainIndex hashIndex : Nat) : List Nat :=
  packAddress height index 16 0 chainIndex hashIndex

/-- `WotsCPk`, `SF_WOTS_C_PK`. -/
def wotsCPublicKeyAddress (height index : Nat) : List Nat := packAddress height index 17 0 0 0

/-- `FxmssTree`, `SF_FXMSS_TREE`. -/
def fxmssTreeAddress (height index : Nat) : List Nat := packAddress height index 18 0 0 0

/-- `WotsCGrind`, `SF_WOTS_C_GRIND`. -/
def wotsCGrindAddress (height index : Nat) : List Nat := packAddress height index 22 0 0 0

end ShrincsProofs.Spec
