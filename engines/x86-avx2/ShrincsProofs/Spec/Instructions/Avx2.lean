/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The AVX2 instructions of x86-64 processors that the Rust crate calls, each in its 256-bit form (`VEX.256`), as the
section "Operation" of its page writes it in Intel's Software Developer's Manual, volume 2, order number 325383-093US.
`SRC[31:0]` of the manual is `dword source 0` here, `SRC[63:32]` is `dword source 1`, and so on. What the manual writes
in the bits of a register above bit 255 is left out: no function of the crate reads them.

These are definitions, written by hand: that a processor does what they say is believed, not proved.
-/
import ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Spec.Instructions.Avx2

open ShrincsProofs.Spec.Sha256 (Word)

/-- What a YMM register holds. -/
abbrev Register := BitVec 256

/-! ## The parts of a register, number 0 in the lowest place -/

def byte (register : Register) (position : Nat) : BitVec 8 := register.extractLsb' (8 * position) 8
def word (register : Register) (position : Nat) : BitVec 16 := register.extractLsb' (16 * position) 16
def dword (register : Register) (position : Nat) : Word := register.extractLsb' (32 * position) 32
def qword (register : Register) (position : Nat) : BitVec 64 := register.extractLsb' (64 * position) 64

/-- A register from its four quadwords. -/
def ofQwords (at_ : Nat → BitVec 64) : Register := at_ 3 ++ at_ 2 ++ at_ 1 ++ at_ 0

/-- A register from its eight doublewords. -/
def ofDwords (at_ : Nat → Word) : Register :=
  at_ 7 ++ at_ 6 ++ at_ 5 ++ at_ 4 ++ at_ 3 ++ at_ 2 ++ at_ 1 ++ at_ 0

/-- A register from its sixteen words. -/
def ofWords (at_ : Nat → BitVec 16) : Register := ofDwords fun position => at_ (2 * position + 1) ++ at_ (2 * position)

/-- A register from its 32 bytes. -/
def ofBytes (at_ : Nat → BitVec 8) : Register := ofWords fun position => at_ (2 * position + 1) ++ at_ (2 * position)

/-! ## The instructions of a verification -/

/-- `VPADDD`, page 4-205: eight sums, each modulo `2 ^ 32`. -/
def paddd (source1 source2 : Register) : Register :=
  ofDwords fun position => dword source1 position + dword source2 position

/-- `VPAND`, page 4-221: `SRC1 AND SRC2`. -/
def pand (source1 source2 : Register) : Register := source1 &&& source2

/-- `VPANDN`, page 4-224: `(NOT SRC1) AND SRC2`. -/
def pandn (source1 source2 : Register) : Register := ~~~source1 &&& source2

/-- `VPOR`, page 4-412: `SRC1 OR SRC2`. -/
def por (source1 source2 : Register) : Register := source1 ||| source2

/-- `VPXOR`, page 4-531: `SRC1 XOR SRC2`. -/
def pxor (source1 source2 : Register) : Register := source1 ^^^ source2

/-- `VPBLENDVB`, page 4-233: each byte is that of the second source when the highest bit of the byte of the mask is one,
that of the first source otherwise. -/
def pblendvb (source1 source2 mask : Register) : Register :=
  ofBytes fun position => if (byte mask position).getLsbD 7 then byte source2 position else byte source1 position

/-- `VPCMPGTD`, page 4-262, and `COMPARE_DWORDS_GREATER`, page 4-260: the doublewords are signed integers. -/
def pcmpgtd (source1 source2 : Register) : Register :=
  ofDwords fun position => if (dword source2 position).slt (dword source1 position) then 0xffffffff else 0

/-- `VPSLLD` with an immediate, page 4-451, and `LOGICAL_LEFT_SHIFT_DWORDS_256b`, page 4-448. -/
def pslld (source : Register) (count : BitVec 8) : Register :=
  if count.toNat > 31 then 0 else ofDwords fun position => dword source position <<< count.toNat

/-- `VPSRLD` with an immediate, page 4-475, and `LOGICAL_RIGHT_SHIFT_DWORDS_256b`, page 4-472. -/
def psrld (source : Register) (count : BitVec 8) : Register :=
  if count.toNat > 31 then 0 else ofDwords fun position => dword source position >>> count.toNat

/-- `VPSRAD` with an immediate, and `ARITHMETIC_RIGHT_SHIFT_DWORDS_256b`, page 4-459: what comes in is the sign. -/
def psrad (source : Register) (count : BitVec 8) : Register :=
  let bounded := if count.toNat > 31 then 32 else count.toNat
  ofDwords fun position => (dword source position).sshiftRight bounded

/-- `VPSHUFB`, page 4-423: each byte is zero, or one of the same half of the source, that four bits choose. -/
def pshufb (source order : Register) : Register :=
  ofBytes fun position =>
    let chooses := byte order position
    if chooses &&& 0x80 = 0x80 then 0 else byte source (16 * (position / 16) + (chooses &&& 0x0f).toNat)

/-- `VPUNPCKHDQ`, page 4-509, and `INTERLEAVE_HIGH_DWORDS_256b`, page 4-507. -/
def punpckhdq (source1 source2 : Register) : Register :=
  ofDwords fun
    | 0 => dword source1 2
    | 1 => dword source2 2
    | 2 => dword source1 3
    | 3 => dword source2 3
    | 4 => dword source1 6
    | 5 => dword source2 6
    | 6 => dword source1 7
    | _ => dword source2 7

/-- `VPUNPCKLDQ`, page 4-519, and `INTERLEAVE_DWORDS_256b`, page 4-517. -/
def punpckldq (source1 source2 : Register) : Register :=
  ofDwords fun
    | 0 => dword source1 0
    | 1 => dword source2 0
    | 2 => dword source1 1
    | 3 => dword source2 1
    | 4 => dword source1 4
    | 5 => dword source2 4
    | 6 => dword source1 5
    | _ => dword source2 5

/-- `VPUNPCKHQDQ`, page 4-510, and `INTERLEAVE_HIGH_QWORDS_256b`, page 4-507. -/
def punpckhqdq (source1 source2 : Register) : Register :=
  ofQwords fun
    | 0 => qword source1 1
    | 1 => qword source2 1
    | 2 => qword source1 3
    | _ => qword source2 3

/-- `VPUNPCKLQDQ`, page 4-520, and `INTERLEAVE_QWORDS_256b`, page 4-517. -/
def punpcklqdq (source1 source2 : Register) : Register :=
  ofQwords fun
    | 0 => qword source1 0
    | 1 => qword source2 0
    | 2 => qword source1 2
    | _ => qword source2 2

/-! ## What the compiler makes of several instructions

The manual does not describe these functions, nor the two `set1` below. They are written from their entries in the Intel
Intrinsics Guide, version 3.6.9 of July 12, 2024. -/

/-- `_mm256_setzero_si256`: every bit is zero. -/
def zero : Register := 0

/-- `_mm256_set1_epi32`: the same doubleword everywhere. -/
def set1Dword (value : Word) : Register := ofDwords fun _ => value

/-- `_mm256_setr_epi32`: eight doublewords, the lowest first. -/
def setrDwords (e0 e1 e2 e3 e4 e5 e6 e7 : Word) : Register :=
  ofDwords fun | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | 5 => e5 | 6 => e6 | _ => e7

/-- `_mm256_set_epi64x`: four quadwords, the highest first. -/
def setQwords (e3 e2 e1 e0 : BitVec 64) : Register := ofQwords fun | 0 => e0 | 1 => e1 | 2 => e2 | _ => e3

/-- `_mm256_extract_epi64`: `(a[255:0] >> (index[1:0] * 64))[63:0]`. -/
def extractQword (source : Register) (index : BitVec 8) : BitVec 64 :=
  (source >>> ((index.extractLsb' 0 2).toNat * 64)).extractLsb' 0 64

/-! ## Those that only a signature needs

The translated text names them: they are in the function that searches a counter, which no verification calls. -/

/-- `_mm256_set1_epi8`: the same byte everywhere. -/
def set1Byte (value : BitVec 8) : Register := ofBytes fun _ => value

/-- `_mm256_set1_epi16`: the same word everywhere. -/
def set1Word (value : BitVec 16) : Register := ofWords fun _ => value

/-- `VPCMPEQD`, page 4-249, and `COMPARE_DWORDS_EQUAL`, page 4-247. -/
def pcmpeqd (source1 source2 : Register) : Register :=
  ofDwords fun position => if dword source1 position = dword source2 position then 0xffffffff else 0

/-- `SaturateToSignedWord`: the nearest number that a signed word holds. -/
def saturateToSignedWord (value : Int) : BitVec 16 := BitVec.ofInt 16 (max (-32768) (min 32767 value))

/-- `VPMADDUBSW`, page 4-311: the bytes of the first source are unsigned, those of the second signed (page 4-310). -/
def pmaddubsw (source1 source2 : Register) : Register :=
  let product (position : Nat) : Int := (byte source1 position).toNat * (byte source2 position).toInt
  ofWords fun position => saturateToSignedWord (product (2 * position + 1) + product (2 * position))

/-- `VPMADDWD`, page 4-315: signed words, and sums modulo `2 ^ 32`. -/
def pmaddwd (source1 source2 : Register) : Register :=
  let product (position : Nat) : Int := (word source1 position).toInt * (word source2 position).toInt
  ofDwords fun position => BitVec.ofInt 32 (product (2 * position) + product (2 * position + 1))

/-- `VPMOVMSKB`, page 4-351: the highest bit of each byte. -/
def pmovmskb (source : Register) : BitVec 32 :=
  BitVec.ofNat 32 (((List.range 32).map fun position =>
    if (byte source position).getLsbD 7 then 2 ^ position else 0).sum)

/-! Examples, checked by the kernel. The manual gives no numbers for these instructions: they are written from its
words. -/

/-- Eight doublewords that say their places. -/
private def places : Register := 0x7777777766666666555555554444444433333333222222221111111100000000
private def others : Register := 0xffffffffeeeeeeeeddddddddccccccccbbbbbbbbaaaaaaaa9999999988888888

example : dword places 6 = 0x66666666 := by decide +kernel
example : ofDwords (dword places) = places := by decide +kernel
example : ofQwords (qword places) = places := by decide +kernel
example : ofWords (word others) = others := by decide +kernel
example : ofBytes (byte others) = others := by decide +kernel

/-- No carry goes from one sum to the next. -/
example : paddd (set1Dword 0xffffffff) (set1Dword 1) = 0 := by decide +kernel
example : pandn 0x0f 0xff = 0xf0 := by decide +kernel

/-- Only the highest bit of each byte of the mask counts. -/
example : pblendvb places others (set1Dword 0x807fff01)
    = 0xff77ff77ee66ee66dd55dd55cc44cc44bb33bb33aa22aa229911991188008800 := by decide +kernel

/-- The numbers are signed: -1 is not greater than 0. -/
example : pcmpgtd (setrDwords 0xffffffff 1 0 0x7fffffff 0 0 0 0) (setrDwords 0 0 0 0x80000000 0xffffffff 0 0 0)
    = setrDwords 0 0xffffffff 0 0xffffffff 0xffffffff 0 0 0 := by decide +kernel
example : pslld (set1Dword 0x80000001) 1 = set1Dword 2 := by decide +kernel
example : pslld places 32 = 0 := by decide +kernel
example : psrld (set1Dword 0x80000001) 1 = set1Dword 0x40000000 := by decide +kernel
example : psrad (set1Dword 0x80000000) 31 = set1Dword 0xffffffff := by decide +kernel
example : psrad (set1Dword 0x80000000) 200 = set1Dword 0xffffffff := by decide +kernel

/-- The high half takes its bytes from the high half, and a byte of the order above 127 gives zero. -/
example : pshufb places (set1Dword 0x80000c8f)
    = 0x0044770000447700004477000044770000003300000033000000330000003300 := by decide +kernel
example : punpckldq places others = setrDwords 0 0x88888888 0x11111111 0x99999999 0x44444444 0xcccccccc 0x55555555
    0xdddddddd := by decide +kernel
example : punpckhdq places others = setrDwords 0x22222222 0xaaaaaaaa 0x33333333 0xbbbbbbbb 0x66666666 0xeeeeeeee
    0x77777777 0xffffffff := by decide +kernel
example : punpcklqdq places others = setrDwords 0 0x11111111 0x88888888 0x99999999 0x44444444 0x55555555 0xcccccccc
    0xdddddddd := by decide +kernel
example : punpckhqdq places others = setrDwords 0x22222222 0x33333333 0xaaaaaaaa 0xbbbbbbbb 0x66666666 0x77777777
    0xeeeeeeee 0xffffffff := by decide +kernel
example : setQwords 3 2 1 0 = setrDwords 0 0 1 0 2 0 3 0 := by decide +kernel
example : extractQword places 2 = 0x5555555544444444 := by decide +kernel
example : extractQword places 1 = 0x3333333322222222 := by decide +kernel

/-- `255 * 127 + 255 * 127` is above 32767, and the bytes of the second source are signed. -/
example : pmaddubsw (set1Byte 0xff) (ofDwords fun _ => 0x7f7f01ff) = set1Dword 0x7fff0000 := by decide +kernel
example : pmaddwd (set1Word 0x8000) (set1Word 0x8000) = set1Dword 0x80000000 := by decide +kernel
example : pmaddwd (set1Word 0xffff) (set1Word 3) = set1Dword 0xfffffffa := by decide +kernel
example : pmovmskb (set1Dword 0x80007fff) = 0x99999999 := by decide +kernel

end ShrincsProofs.Spec.Instructions.Avx2
