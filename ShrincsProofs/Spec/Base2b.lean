/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`base_2b` of BIP 363 ("base_2b(...)"), which is Algorithm 4 of FIPS 205: the leading
`outLen * b` bits of a byte string, read as `outLen` numbers of `b` bits each, most significant
bit first.

FIPS 205 asks for a string of at least `ceil(outLen * b / 8)` bytes. Both implementations read
zeros past the end of a shorter one, and this specification says the same, so that it covers
every input they accept.

Bytes are natural numbers here, each below 256 where it matters: the statement stays readable,
and the same text can be read by Rocq (through `rocq-lean-import`) for the proof of the C.
-/

namespace ShrincsProofs.Spec

/-- Bits in a byte. -/
def bitsPerByte : Nat := 8

/-- The byte at `index`, zero past the end: what both implementations read. Written out rather
than with the library's lookup, so that the definition stands on natural numbers and lists only. -/
def byteAt : List Nat → Nat → Nat
  | [], _ => 0
  | byte :: _, 0 => byte
  | _ :: rest, index + 1 => byteAt rest index

/-- Bit `position` of `bytes`, counted from the most significant bit of the first byte; zero past
the end. -/
def bitAt (bytes : List Nat) (position : Nat) : Nat :=
  byteAt bytes (position / bitsPerByte) / 2 ^ (bitsPerByte - 1 - position % bitsPerByte) % 2

/-- The number that `width` bits of `bytes` write, starting at bit `start`, most significant
first. -/
def bitsValue (bytes : List Nat) (start width : Nat) : Nat :=
  (List.range width).foldl (fun value offset => 2 * value + bitAt bytes (start + offset)) 0

/-- `base_2b(bytes, b, outLen)`: value `i` is written by bits `i * b` to `i * b + b - 1`. -/
def base2b (bytes : List Nat) (b outLen : Nat) : List Nat :=
  (List.range outLen).map fun index => bitsValue bytes (index * b) b

/-! Examples, checked by the kernel (`decide`), never by compiled code. -/

/-- Four-bit values: the WOTS-TW chains of BIP 363 read a hash this way. -/
example : base2b [0x12, 0xab] 4 4 = [1, 2, 10, 11] := by decide

/-- Past the end of the string: zeros. -/
example : base2b [0xff] 4 3 = [15, 15, 0] := by decide

/-- Thirteen-bit values, as the FORS indexes of BIP 363 (`a = 13`): the first value is the top
13 bits of `0xffff`, the second the remaining 3 bits followed by zeros. -/
example : base2b [0xff, 0xff] 13 2 = [8191, 7168] := by decide

end ShrincsProofs.Spec
