/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The types of Rust that the translation of the engines of x86-64 leaves to define.
-/
import Aeneas
import ShrincsProofs.Spec.Instructions.Avx2
import ShrincsProofs.Spec.Instructions.X86

/-- `__m128i`: what an XMM register holds. -/
@[rust_type "core::core_arch::x86::__m128i"]
abbrev core.core_arch.x86.__m128i : Type := ShrincsProofs.Spec.Instructions.X86.Register

/-- `__m256i`: what a YMM register holds. -/
@[rust_type "core::core_arch::x86::__m256i"]
abbrev core.core_arch.x86.__m256i : Type := ShrincsProofs.Spec.Instructions.Avx2.Register
