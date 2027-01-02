/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The instructions of 64-bit Arm processors that the Rust crate calls for SHA-256, each as the part "Operation" of its
entry says it in "Arm A64 Instruction Set for A-profile architecture", DDI 0602, version 2025-06 (ID062025), in the order
of that document, which is that of the alphabet. Each definition gives the printed page of its entry. The functions that
several entries share are in the part "Shared Pseudocode Functions".

The element `e` of 32 bits of a register `V`, `Elem[V, e, 32]` in the document (page 5788), is `word V e` here, that of 8
bits is `byte V e`, and so on. `V[d]`, the register that an instruction reads and writes, is called `destination`. A test
of whether the processor lets a program use its vectors opens each entry: it is not written here.

These are definitions: that a processor does what they say is believed, not proved.
-/
import ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Spec.Instructions.Arm

open ShrincsProofs.Spec.Sha256 (Word)

/-- What a register `V0` to `V31` holds. -/
abbrev Register := BitVec 128

/-- The lower half of a register, which an instruction with 64-bit operands takes. -/
abbrev HalfRegister := BitVec 64

/-! ## Elements of a register, number 0 in the lowest place -/

def byte (register : Register) (position : Nat) : BitVec 8 := register.extractLsb' (8 * position) 8
def halfword (register : Register) (position : Nat) : BitVec 16 := register.extractLsb' (16 * position) 16
def word (register : Register) (position : Nat) : Word := register.extractLsb' (32 * position) 32
def doubleword (register : Register) (position : Nat) : BitVec 64 := register.extractLsb' (64 * position) 64

/-- A register from its four words. -/
def ofWords (element : Nat → Word) : Register := element 3 ++ element 2 ++ element 1 ++ element 0

/-- The same for the two elements of 64 bits. -/
def ofDoublewords (element : Nat → BitVec 64) : Register := element 1 ++ element 0

/-- The same for the eight elements of 16 bits. -/
def ofHalfwords (element : Nat → BitVec 16) : Register :=
  ofWords fun position => element (2 * position + 1) ++ element (2 * position)

/-- The same for the sixteen elements of 8 bits. -/
def ofBytes (element : Nat → BitVec 8) : Register :=
  ofHalfwords fun position => element (2 * position + 1) ++ element (2 * position)

/-! ## What the instructions for SHA-256 share -/

/-- `SHAchoose`, page 5806. -/
def shaChoose (x y z : Word) : Word := ((y ^^^ z) &&& x) ^^^ z
/-- `SHAmajority`, page 5806. -/
def shaMajority (x y z : Word) : Word := (x &&& y) ||| ((x ||| y) &&& z)
/-- `SHAhashSIGMA0`, page 5806. -/
def shaHashSigma0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
/-- `SHAhashSIGMA1`, page 5806. -/
def shaHashSigma1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- The variables `X` and `Y` of `SHA256hash`. -/
structure Variables where
  x : Register
  y : Register

/-- One turn of the loop of `SHA256hash`, on the element `w` of `W`. Its last line, `<Y, X> = ROL(Y:X, 32)`, moves each
word one place up, and the highest of each register into the lowest of the other. -/
def nextVariables (now : Variables) (w : Word) : Variables :=
  let chs := shaChoose (word now.y 0) (word now.y 1) (word now.y 2)
  let maj := shaMajority (word now.x 0) (word now.x 1) (word now.x 2)
  let t := word now.y 3 + shaHashSigma1 (word now.y 0) + chs + w
  let x3 := t + word now.x 3
  let y3 := t + shaHashSigma0 (word now.x 0) + maj
  { x := word now.x 2 ++ word now.x 1 ++ word now.x 0 ++ y3
    y := word now.y 2 ++ word now.y 1 ++ word now.y 0 ++ x3 }

/-- `SHA256hash(X, Y, W, part1)`, page 5806, before its last line, which gives `X` or `Y`. -/
def sha256hash (x y w : Register) : Variables :=
  nextVariables (nextVariables (nextVariables (nextVariables { x, y } (word w 0)) (word w 1)) (word w 2)) (word w 3)

/-! ## The instructions -/

/-- `ADD` (vector), page 1081, elements of 8 bits. -/
def addBytes (n m : Register) : Register := ofBytes fun e => byte n e + byte m e

/-- `ADD` (vector), page 1081, elements of 32 bits. -/
def addWords (n m : Register) : Register := ofWords fun e => word n e + word m e

/-- `AND` (vector), page 1094. -/
def and (n m : Register) : Register := n &&& m

/-- `BSL`, page 1117: the bits of `n` where `destination` has a 1, those of `m` elsewhere. -/
def bsl (destination n m : Register) : Register := m ^^^ ((m ^^^ n) &&& destination)

/-- `DUP` (element), page 1147, elements of 32 bits: one of them, everywhere. -/
def dupElement (n : Register) (index : Nat) : Register := ofWords fun _ => word n index

/-- `DUP` (general), page 1150, elements of 32 bits. -/
def dupWord (value : Word) : Register := ofWords fun _ => value

/-- `DUP` (general), page 1150, elements of 8 bits. -/
def dupByte (value : BitVec 8) : Register := ofBytes fun _ => value

/-- `EOR` (vector), page 1152. -/
def eor (n m : Register) : Register := m ^^^ n

/-- `EXT`, page 1155: 16 bytes of `m:n`, from the byte `position` on. -/
def ext (n m : Register) (position : Nat) : Register := (m ++ n).extractLsb' (position * 8) 128

/-- `INS` (element), page 1522, a double word into the upper half of a register whose lower half is `low`. -/
def insUpperHalf (low high : HalfRegister) : Register := high ++ low

/-- `REV32`, page 1670, elements of 8 bits: the four bytes of each word, the other way round. -/
def rev32Bytes (n : Register) : Register :=
  ofWords fun e => byte n (4 * e) ++ byte n (4 * e + 1) ++ byte n (4 * e + 2) ++ byte n (4 * e + 3)

/-- `REV32`, page 1670, elements of 16 bits: the two halves of each word, the other way round. -/
def rev32Halfwords (n : Register) : Register := ofWords fun e => halfword n (2 * e) ++ halfword n (2 * e + 1)

/-- `SHA256H`, page 1720: `SHA256hash(V[d], V[n], V[m], TRUE)`. -/
def sha256h (destination n m : Register) : Register := (sha256hash destination n m).x

/-- `SHA256H2`, page 1721: `SHA256hash(V[n], V[d], V[m], FALSE)`. -/
def sha256h2 (destination n m : Register) : Register := (sha256hash n destination m).y

/-- `SHA256SU0`, page 1722: `T` is `V[n]<31:0> : V[d]<127:32>`. -/
def sha256su0 (destination n : Register) : Register :=
  let t : Register := word n 0 ++ word destination 3 ++ word destination 2 ++ word destination 1
  ofWords fun e =>
    let elt := word t e
    (elt.rotateRight 7 ^^^ elt.rotateRight 18 ^^^ (elt >>> 3)) + word destination e

/-- `SHA256SU1`, page 1723: `T0` is `V[m]<31:0> : V[n]<127:32>`. The two last words take the two first ones of the result. -/
def sha256su1 (destination n m : Register) : Register :=
  let t0 : Register := word m 0 ++ word n 3 ++ word n 2 ++ word n 1
  let next (elt : Word) (e : Nat) : Word :=
    (elt.rotateRight 17 ^^^ elt.rotateRight 19 ^^^ (elt >>> 10)) + word destination e + word t0 e
  let result0 := next (word m 2) 0
  let result1 := next (word m 3) 1
  next result1 3 ++ next result0 2 ++ result1 ++ result0

/-- `SHL`, page 1733, elements of 32 bits. -/
def shl (n : Register) (shift : Nat) : Register := ofWords fun e => word n e <<< shift

/-- `SLI`, page 1741, elements of 32 bits: the bits that the shift leaves empty keep those of `destination`. -/
def sli (destination n : Register) (shift : Nat) : Register :=
  ofWords fun e => (word destination e &&& ~~~(BitVec.allOnes 32 <<< shift)) ||| (word n e <<< shift)

/-- `SRI`, page 1869, elements of 32 bits: the same, the other way. -/
def sri (destination n : Register) (shift : Nat) : Register :=
  ofWords fun e => (word destination e &&& ~~~(BitVec.allOnes 32 >>> shift)) ||| (word n e >>> shift)

/-- `TRN1`, page 1987, elements of 32 bits. -/
def trn1Words (n m : Register) : Register := word m 2 ++ word n 2 ++ word m 0 ++ word n 0

/-- `TRN1`, page 1987, elements of 64 bits. -/
def trn1Doublewords (n m : Register) : Register := doubleword m 0 ++ doubleword n 0

/-- `TRN2`, page 1989, elements of 32 bits. -/
def trn2Words (n m : Register) : Register := word m 3 ++ word n 3 ++ word m 1 ++ word n 1

/-- `TRN2`, page 1989, elements of 64 bits. -/
def trn2Doublewords (n m : Register) : Register := doubleword m 1 ++ doubleword n 1

/-- `UADDLV`, page 2005, elements of 8 bits: their sum, on 16 bits. -/
def uaddlvBytes (n : Register) : BitVec 16 :=
  (List.range 16).foldl (fun sum e => sum + (byte n e).zeroExtend 16) 0

/-- `UMOV`, page 2054, an element of 32 bits. -/
def umovWord (n : Register) (index : Nat) : Word := word n index

/-- `UMOV`, page 2054, an element of 64 bits. -/
def umovDoubleword (n : Register) (index : Nat) : BitVec 64 := doubleword n index

/-- `USHL`, page 2099, elements of 32 bits: the lowest byte of each element of `m` is a signed shift, to the left, or to
the right when it is negative. The document first brings a shift past 33 back to 33 (`ShiftSat`, page 5985): past 31,
nothing is left of 32 bits either way. -/
def ushl (n m : Register) : Register := ofWords fun e =>
  let shift := ((word m e).extractLsb' 0 8).toInt
  if 0 ≤ shift then word n e <<< shift.toNat else word n e >>> (-shift).toNat

/-- `USHR`, page 2103, elements of 8 bits. -/
def ushrBytes (n : Register) (shift : Nat) : Register := ofBytes fun e => byte n e >>> shift

/-- `USHR`, page 2103, elements of 32 bits. -/
def ushrWords (n : Register) (shift : Nat) : Register := ofWords fun e => word n e >>> shift

/-! Examples, checked by the kernel: those of SHA-256 are from the example "abc" of FIPS 180-2, appendix B.1, which
gives every round, and the others are worked out by hand. -/

/-- No carry goes from one sum to the next. -/
example : addWords 0xffffffffffffffff8000000000000001 0x00000001000000028000000000000002
    = 0x00000000000000010000000000000003 := by decide +kernel
example : addBytes 0xff0000000000000000000000000000ff 0x01000000000000000000000000000001 = 0 := by decide +kernel
example : bsl 0xffff0000ffff0000ffff0000ffff0000 0x11111111111111111111111111111111 0x22222222222222222222222222222222
    = 0x11112222111122221111222211112222 := by decide +kernel
example : ext 0x0f0e0d0c0b0a09080706050403020100 0x1f1e1d1c1b1a19181716151413121110 4
    = 0x131211100f0e0d0c0b0a090807060504 := by decide +kernel
example : rev32Bytes 0x0f0e0d0c0b0a09080706050403020100 = 0x0c0d0e0f08090a0b0405060700010203 := by decide +kernel
example : rev32Halfwords 0x00070006000500040003000200010000 = 0x00060007000400050002000300000001 := by decide +kernel
example : sli 0x0000ffff0000ffff0000ffff0000ffff 0x12345678123456781234567812345678 16
    = 0x5678ffff5678ffff5678ffff5678ffff := by decide +kernel
example : sri 0xffff0000ffff0000ffff0000ffff0000 0x12345678123456781234567812345678 16
    = 0xffff1234ffff1234ffff1234ffff1234 := by decide +kernel
example : trn1Words 0x33333333222222221111111100000000 0x77777777666666665555555544444444
    = 0x66666666222222224444444400000000 := by decide +kernel
example : trn2Words 0x33333333222222221111111100000000 0x77777777666666665555555544444444
    = 0x77777777333333335555555511111111 := by decide +kernel
example : uaddlvBytes 0xffffffffffffffffffffffffffffffff = 4080 := by decide +kernel
/-- By 4 to the left, by 4 to the right, by 32 to the right, and not at all. -/
example : ushl 0x12345678123456781234567812345678 0x00000000000000e0000000fc00000004
    = 0x12345678000000000123456723456780 := by decide +kernel

/-- Rounds 0 to 3 of "abc", from the initial hash value: `a b c d`, then `e f g h`, after round 3. -/
example :
    let abcd : Register := 0xa54ff53a3c6ef372bb67ae856a09e667
    let efgh : Register := 0x5be0cd191f83d9ab9b05688c510e527f
    let sums : Register := addWords 0x00000000000000000000000061626380 0xe9b5dba5b5c0fbcf71374491428a2f98
    (sha256h abcd efgh sums, sha256h2 efgh abcd sums)
      = (0x5d6aebcd5a6ad9adc8c347a7d550f666, 0xfa2a462278ce7989f92939eb24e00850) := by decide +kernel

/-- `W_16` to `W_19` of "abc", as the crate computes them: 61626380, 000f0000, 7da86405 and 600003c6. -/
example :
    let words0 : Register := 0x00000000000000000000000061626380
    let words12 : Register := 0x00000018000000000000000000000000
    sha256su1 (sha256su0 words0 0) 0 words12 = 0x600003c67da86405000f000061626380 := by decide +kernel

end ShrincsProofs.Spec.Instructions.Arm
