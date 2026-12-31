/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

From a hash to the indexes of the chains: the WOTS-TW message map with its checksum, and the
constant sum of WOTS+C (BIP 363, `wots_tw_message_to_indexes` and `wots_c_map_digest` after
`H_grind`), as the BIP writes them, with its parameters: chains of 4 bits, 32 message chains and
3 checksum chains for WOTS-TW, 32 chains and the sum 240 for WOTS+C. Natural numbers and lists only.
-/
import ShrincsProofs.Spec.Base2b

namespace ShrincsProofs.Spec

/-- `WOTS_TW_CHAIN_BITS` and `WOTS_C_CHAIN_BITS`: bits of a chain index. -/
def chainBits : Nat := 4
/-- `WOTS_TW_CHAIN_COUNT1`: chains of the message, `ceildiv(128, 4)`. -/
def wotsTwMessageChains : Nat := 32
/-- `WOTS_TW_CHAIN_COUNT2`: chains of the checksum. -/
def wotsTwChecksumChains : Nat := 3
/-- `WOTS_TW_CHECKSUM_MAX`: the largest checksum, `32 * 15`. -/
def wotsTwChecksumMax : Nat := 480
/-- `WOTS_C_CHAIN_COUNT`: chains of a WOTS+C key. -/
def wotsCChains : Nat := 32
/-- `WOTS_C_CONSTANT_SUM`: the sum every WOTS+C index set reaches. -/
def wotsCConstantSum : Nat := 240

/-- `sum` of the BIP: the sum of a list of indexes. -/
def indexSum (indexes : List Nat) : Nat :=
  indexes.foldl (fun total index => total + index) 0

/-- `wots_tw_message_to_indexes`: the 32 indexes of the message, then the checksum
`480 - sum` on 3 indexes, the one at position `2 - i` holding bits `4i` to `4i + 3`. -/
def wotsTwMessageToIndexes (message : List Nat) : List Nat :=
  let messageIndexes := base2b message chainBits wotsTwMessageChains
  let checksum := wotsTwChecksumMax - indexSum messageIndexes
  messageIndexes ++ (List.range wotsTwChecksumChains).reverse.map fun shiftIndex =>
    checksum / 2 ^ (chainBits * shiftIndex) % 2 ^ chainBits

/-- `wots_c_map_digest`, after `H_grind`: the indexes of a grinding hash if their sum is 240,
none otherwise. -/
def wotsCConstantSumIndexes (grindHash : List Nat) : Option (List Nat) :=
  let indexes := base2b grindHash chainBits wotsCChains
  if indexSum indexes = wotsCConstantSum then some indexes else none

/-! Examples, checked by the kernel. -/

/-- The worked example of BIP 363 ("WOTS-TW", "Example"): the checksum 260 is appended as
`1, 0, 4`. -/
example : wotsTwMessageToIndexes
    [0xab, 0x22, 0x3c, 0xf8, 0x12, 0x82, 0x2a, 0x9d, 0xab, 0x22, 0x3c, 0xf8, 0x12, 0x82, 0x2a, 0x9d]
    = [10, 11, 2, 2, 3, 12, 15, 8, 1, 2, 8, 2, 2, 10, 9, 13,
       10, 11, 2, 2, 3, 12, 15, 8, 1, 2, 8, 2, 2, 10, 9, 13, 1, 0, 4] := by decide

/-- Fifteen bytes of `0x77` and one of `0x87`: thirty indexes of 7, an 8, a 7, sum 225 + 8 = 233,
not 240. -/
example : wotsCConstantSumIndexes ((List.replicate 15 0x77) ++ [0x87]) = none := by decide

/-- Sixteen bytes of `0x78`: sixteen indexes of 7 and sixteen of 8, sum 240. -/
example : wotsCConstantSumIndexes (List.replicate 16 0x78)
    = some (List.flatten (List.replicate 16 [7, 8])) := by decide

end ShrincsProofs.Spec
