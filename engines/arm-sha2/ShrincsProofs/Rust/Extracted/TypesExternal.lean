/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The types of Rust that the translation of the engine on the SHA-2 instructions of 64-bit Arm processors leaves to
define: what a vector register holds, or its lower half. They differ for the compiler only, by the elements they name.
-/
import Aeneas
import ShrincsProofs.Spec.Instructions.Arm

/-- `uint8x16_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint8x16_t"]
abbrev core.core_arch.arm_shared.neon.uint8x16_t : Type := ShrincsProofs.Spec.Instructions.Arm.Register

/-- `uint32x4_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint32x4_t"]
abbrev core.core_arch.arm_shared.neon.uint32x4_t : Type := ShrincsProofs.Spec.Instructions.Arm.Register

/-- `uint64x2_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint64x2_t"]
abbrev core.core_arch.arm_shared.neon.uint64x2_t : Type := ShrincsProofs.Spec.Instructions.Arm.Register

/-- `uint32x2_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint32x2_t"]
abbrev core.core_arch.arm_shared.neon.uint32x2_t : Type := ShrincsProofs.Spec.Instructions.Arm.HalfRegister

/-- `uint64x1_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint64x1_t"]
abbrev core.core_arch.arm_shared.neon.uint64x1_t : Type := ShrincsProofs.Spec.Instructions.Arm.HalfRegister

/-- `int32x4_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::int32x4_t"]
abbrev core.core_arch.arm_shared.neon.int32x4_t : Type := ShrincsProofs.Spec.Instructions.Arm.Register

/-- `uint16x8_t`. -/
@[rust_type "core::core_arch::arm_shared::neon::uint16x8_t"]
abbrev core.core_arch.arm_shared.neon.uint16x8_t : Type := ShrincsProofs.Spec.Instructions.Arm.Register
