/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The hashes of BIP 363 a verification computes ("Tweakable Hash Functions", "Message Digest Functions"), each
one a SHA-256 of FIPS 180-4 on the bytes the BIP writes.
-/
import ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Spec
open Sha256 (bigEndian sha256)

/-- `x[first:last]` of the BIP: the bytes from `first` up to but not including `last`. -/
def slice (bytes : List Nat) (first last : Nat) : List Nat := (bytes.drop first).take (last - first)

/-- `from_bytes`: the number whose big-endian encoding is these bytes. -/
def fromBytes (bytes : List Nat) : Nat := bytes.foldl (fun value byte => 256 * value + byte) 0

/-- `zeros(count)`. -/
def zeros (count : Nat) : List Nat := List.replicate count 0

/-- What `T_sl`, `T_sf`, `T_k`, `F` and `H` all are: `sha256(pk_seed + zeros(48) + ADRS + input)[:16]`. -/
def tweakableHash (pkSeed address input : List Nat) : List Nat :=
  (sha256 (pkSeed ++ zeros 48 ++ address ++ input)).take 16

/-- `H_grind`: of the address, the first 10 bytes only. -/
def grindHash (pkSeed address digest : List Nat) (counter : Nat) : List Nat :=
  (sha256 (pkSeed ++ zeros 48 ++ address.take 10 ++ digest ++ zeros 8 ++ bigEndian 2 counter)).take 16

/-- `H_msg_sf`. -/
def statefulMessageDigest (randomizer pkSeed sfRoot : List Nat) (leafHeight leafIndex : Nat) (message : List Nat) :
    List Nat :=
  let leaf := bigEndian 1 leafHeight ++ bigEndian 8 leafIndex
  sha256 (randomizer ++ pkSeed ++ sha256 (randomizer ++ pkSeed ++ sfRoot ++ leaf ++ message) ++ leaf)

/-- `H_msg_sl`. -/
def statelessMessageDigest (randomizer pkSeed slRoot message : List Nat) : List Nat :=
  sha256 (randomizer ++ pkSeed ++ sha256 (randomizer ++ pkSeed ++ slRoot ++ message) ++ zeros 4)

end ShrincsProofs.Spec
