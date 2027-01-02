/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The nine instructions of x86-64 processors that the Rust crate calls for SHA-256, each as the section
"Operation" of its page writes it in Intel's Software Developer's Manual, volume 2, order number
325383-093US. `SRC[31:0]` of the manual is `dword source 0` here, `SRC[63:32]` is `dword source 1`, and so on.

These are definitions, written by hand: that a processor does what they say is believed, not proved.
-/
import ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Spec.Instructions.X86

open ShrincsProofs.Spec.Sha256 (Word choose majority bigSigma0 bigSigma1 smallSigma0 smallSigma1)

/-- What an XMM register holds. -/
abbrev Register := BitVec 128

/-- The double word number `position` of a register, number 0 in the lowest place. -/
def dword (register : Register) (position : Nat) : Word := register.extractLsb' (32 * position) 32

/-- A register from its four double words, the highest first, as the manual names them from bit 127 down. -/
def ofDwords (dword3 dword2 dword1 dword0 : Word) : Register := dword3 ++ dword2 ++ dword1 ++ dword0

/-- `_mm_setzero_si128`, page C-14: every bit is zero. -/
def zero : Register := 0

/-- `_mm_set_epi32`, page C-14: four double words into a register, the highest first. -/
def set (dword3 dword2 dword1 dword0 : Word) : Register := ofDwords dword3 dword2 dword1 dword0

/-- `PADDD`, pages 4-203 and 4-204: four sums, each modulo `2 ^ 32`. -/
def paddd (destination source : Register) : Register :=
  ofDwords (dword destination 3 + dword source 3) (dword destination 2 + dword source 2)
    (dword destination 1 + dword source 1) (dword destination 0 + dword source 0)

/-- `PALIGNR` with 128-bit operands, page 4-218: `((DEST << 128) OR SRC) >> (imm8 * 8)`, its 128 lowest bits. -/
def palignr (destination source : Register) (immediate : BitVec 8) : Register :=
  ((destination ++ source) >>> (immediate.toNat * 8)).extractLsb' 0 128

/-- `PEXTRD`, page 4-287: `SEL := COUNT[1:0]`, then `(SRC >> SEL * 32) AND FFFF_FFFFH`. -/
def pextrd (source : Register) (immediate : BitVec 8) : Word :=
  (source >>> ((immediate.extractLsb' 0 2).toNat * 32)).extractLsb' 0 32

/-- `PSHUFD`, page 4-427: each double word is one of the source, that two bits of the immediate choose. -/
def pshufd (source : Register) (order : BitVec 8) : Register :=
  let chosen (position : Nat) : Word := (source >>> ((order.extractLsb' (2 * position) 2).toNat * 32)).extractLsb' 0 32
  ofDwords (chosen 3) (chosen 2) (chosen 1) (chosen 0)

/-! The functions `Ch`, `Maj`, `Σ0`, `Σ1`, `σ0` and `σ1` of page 4-6 are those of FIPS 180-4. -/

/-- `SHA256MSG1`, page 4-636. -/
def sha256msg1 (source1 source2 : Register) : Register :=
  let w4 := dword source2 0
  let w3 := dword source1 3
  let w2 := dword source1 2
  let w1 := dword source1 1
  let w0 := dword source1 0
  ofDwords (w3 + smallSigma0 w4) (w2 + smallSigma0 w3) (w1 + smallSigma0 w2) (w0 + smallSigma0 w1)

/-- `SHA256MSG2`, page 4-637. -/
def sha256msg2 (source1 source2 : Register) : Register :=
  let w14 := dword source2 2
  let w15 := dword source2 3
  let w16 := dword source1 0 + smallSigma1 w14
  let w17 := dword source1 1 + smallSigma1 w15
  let w18 := dword source1 2 + smallSigma1 w16
  let w19 := dword source1 3 + smallSigma1 w17
  ofDwords w19 w18 w17 w16

/-- The variables of `SHA256RNDS2` after `i` rounds: `A_i` to `H_i`. -/
structure Variables where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

/-- The body of the loop of `SHA256RNDS2`. -/
def nextVariables (now : Variables) (constantPlusWord : Word) : Variables where
  a := choose now.e now.f now.g + bigSigma1 now.e + constantPlusWord + now.h + majority now.a now.b now.c
    + bigSigma0 now.a
  b := now.a
  c := now.b
  d := now.c
  e := choose now.e now.f now.g + bigSigma1 now.e + constantPlusWord + now.h + now.d
  f := now.e
  g := now.f
  h := now.g

/-- `SHA256RNDS2`, page 4-638: `C`, `D`, `G` and `H` come from the first source, `A`, `B`, `E` and `F` from the second,
the two sums of a constant and a word from `XMM0`. -/
def sha256rnds2 (source1 source2 xmm0 : Register) : Register :=
  let start : Variables := {
    a := dword source2 3
    b := dword source2 2
    c := dword source1 3
    d := dword source1 2
    e := dword source2 1
    f := dword source2 0
    g := dword source1 1
    h := dword source1 0 }
  let last := nextVariables (nextVariables start (dword xmm0 0)) (dword xmm0 1)
  ofDwords last.a last.b last.e last.f

/-! Examples, checked by the kernel. The manual gives no numbers for these instructions: they are written from its
words, and those of SHA-256 from the example "abc" of FIPS 180-2, appendix B.1, which gives every round. -/

example : ofDwords 0x33333333 0x22222222 0x11111111 0x00000000 = 0x33333333222222221111111100000000 := by decide +kernel

example : dword 0x33333333222222221111111100000000 2 = 0x22222222 := by decide +kernel

/-- No carry goes from one sum to the next. -/
example : paddd 0xffffffffffffffff8000000000000001 0x00000001000000028000000000000002
    = 0x00000000000000010000000000000003 := by decide +kernel

example : palignr 0x1f1e1d1c1b1a19181716151413121110 0x0f0e0d0c0b0a09080706050403020100 4
    = 0x131211100f0e0d0c0b0a090807060504 := by decide +kernel

/-- Past 31 bytes, nothing is left. -/
example : palignr 0x1f1e1d1c1b1a19181716151413121110 0x0f0e0d0c0b0a09080706050403020100 32 = 0 := by decide +kernel

example : pextrd 0x33333333222222221111111100000000 3 = 0x33333333 := by decide +kernel

/-- Only the two lowest bits of the immediate count. -/
example : pextrd 0x33333333222222221111111100000000 6 = 0x22222222 := by decide +kernel

example : pshufd 0x33333333222222221111111100000000 0x0e = 0x00000000000000003333333322222222 := by decide +kernel

/-- `0b00_01_10_11` turns the four double words round. -/
example : pshufd 0x33333333222222221111111100000000 0x1b = 0x00000000111111112222222233333333 := by decide +kernel

/-- Rounds 0 and 1 of "abc", from the initial hash value: `A`, `B`, `E` and `F` after round 1. -/
example : sha256rnds2 0x3c6ef372a54ff53a1f83d9ab5be0cd19 0x6a09e667bb67ae85510e527f9b05688c
    (ofDwords 0 0 (0x71374491 + 0x00000000) (0x428a2f98 + 0x61626380))
    = 0x5a6ad9ad5d6aebcd78ce7989fa2a4622 := by decide +kernel

/-- `W_16` to `W_19` of "abc", as the crate computes them: 61626380, 000f0000, 7da86405 and 600003c6. -/
example :
    let words0 : Register := 0x00000000000000000000000061626380
    let words12 : Register := 0x00000018000000000000000000000000
    sha256msg2 (paddd (sha256msg1 words0 0) (palignr words12 0 4)) words12
      = 0x600003c67da86405000f000061626380 := by decide +kernel

end ShrincsProofs.Spec.Instructions.X86
