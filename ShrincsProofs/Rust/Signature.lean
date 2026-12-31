/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The decoding of a stateful signature (`src/signature.rs`), as Aeneas translated it: it refuses a signature for the
reasons of `shrincs_verify` in the BIP and no other, and cuts the rest where the BIP does.
-/
import ShrincsProofs.Spec.Verify
import ShrincsProofs.Rust.WotsC

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Addresses
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Chains
open ShrincsProofs.Rust.HashValues ShrincsProofs.Rust.WotsC

namespace ShrincsProofs.Rust.Signature

open bitcoin2050_shrincs

/-! ## The sizes -/

/-- `ceildiv(count, 8)`, the bytes of `count` bits. -/
theorem bytes_of_bits_spec (count : Std.Usize) :
    core.num.Usize.div_ceil count 8#usize ⦃ bytes => bytes.val = (count.val + 7) / 8 ⦄ := by
  unfold core.num.Usize.div_ceil UScalar.div_ceil
  split
  · rename_i zero
    simp at zero
  · simp only [WP.spec_ok, UScalar.ofNatCore_val_eq]
    rw [Nat.ceilDiv_eq_add_pred_div]
    rfl

theorem leaf_index_size_spec (depth : Std.U8) :
    params.leaf_index_size_bytes depth ⦃ size => size.val = leafIndexSize depth.val ⦄ := by
  have index_bits : params.FXMSS_INDEX_BITS.val = 32 := by simp [params.FXMSS_INDEX_BITS]
  have wide : (UScalar.cast .U32 depth).val = depth.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  unfold params.leaf_index_size_bytes params.ceildiv
  simp only [lift, bind_ok]
  split
  · rename_i deep
    have deep_value : 32 ≤ depth.val := by
      have : params.FXMSS_INDEX_BITS.val ≤ (UScalar.cast .U32 depth).val := deep
      omega
    apply WP.spec_mono (bytes_of_bits_spec _)
    intro size size_is
    have bits : (UScalar.cast .Usize params.FXMSS_INDEX_BITS).val = 32 := by
      rw [UScalar.cast_val_eq, index_bits]
      exact Nat.mod_eq_of_lt (by have := (32#usize : Std.Usize).hBounds; simpa using this)
    rw [size_is, bits, leafIndexSize, Nat.min_eq_right deep_value]
  · rename_i shallow
    have shallow_value : depth.val < 32 := by
      have : ¬ params.FXMSS_INDEX_BITS.val ≤ (UScalar.cast .U32 depth).val := shallow
      omega
    apply WP.spec_mono (bytes_of_bits_spec _)
    intro size size_is
    have bits : (UScalar.cast .Usize depth).val = depth.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := (32#usize : Std.Usize).hBounds; simp at this; scalar_tac)
    rw [size_is, bits, leafIndexSize, Nat.min_eq_left (by omega)]

/-! ## The leaf index -/

/-- The big-endian number of at most four bytes. -/
theorem decode_leaf_index_spec (bytes : Slice Std.U8) (short : bytes.length ≤ 4) :
    signature.decode_leaf_index bytes ⦃ index => index.val = fromBytes (byteValues bytes.val) ⦄ := by
  unfold signature.decode_leaf_index signature.decode_leaf_index_loop
  apply loop.spec_decr_nat (fun current => bytes.length - current.2.val)
    (fun current => current.2.val ≤ bytes.length ∧ current.1.val < 256 ^ current.2.val ∧
      current.1.val = fromBytes ((byteValues bytes.val).take current.2.val))
  · rintro ⟨current, position⟩ ⟨position_low, small, read⟩
    unfold signature.decode_leaf_index_loop.body
    dsimp only at position_low small read ⊢
    split
    · rename_i below
      have inside : position.val < bytes.length := by scalar_tac
      obtain ⟨byte, byte_is, byte_value⟩ := byte_read bytes position inside
      have byte_small : byte.val < 256 := by scalar_tac
      have power : 256 ^ position.val ≤ 256 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have shifted_small : current.val * 256 < 2 ^ 32 := by omega
      step as ⟨ shifted, shifted_is, shifted_bits ⟩
      have shifted_value : shifted.val = current.val * 256 := by
        rw [shifted_is, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using shifted_small)
      have wide : (core.convert.num.FromU32U8.from byte).val = byte.val := by simp
      simp only [byte_is, bind_ok, lift]
      step as ⟨ next, next_is ⟩
      have joined : (shifted ||| core.convert.num.FromU32U8.from byte).val = 256 * current.val + byte.val := by
        rw [UScalar.val_or, wide, shifted_value, show current.val * 256 = 2 ^ 8 * current.val by ring,
          ← Nat.two_pow_add_eq_or_of_lt (by omega)]
      have taken : (byteValues bytes.val).take (position.val + 1)
          = (byteValues bytes.val).take position.val ++ [byte.val] := by
        have inside_values : position.val < (byteValues bytes.val).length := by rw [byteValues_length]; exact inside
        rw [List.take_add_one, byte_value, List.getElem?_eq_getElem inside_values, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem inside_values]
        rfl
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [joined, next_is, Nat.pow_succ]
        omega
      · rw [joined, next_is, taken, fromBytes_append, ← read]
        simp [fromBytes]
    · rename_i not_below
      have all : position.val = bytes.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [read, all, List.take_of_length_le (Nat.le_of_eq (byteValues_length _))]
  · exact ⟨by simp, by simp, by simp [fromBytes]⟩

theorem index_fits_depth_spec (index : Std.U32) (depth : Std.U8) :
    signature.index_fits_depth index depth ⦃ fits =>
      fits = decide (¬ (depth.val < 32 ∧ 2 ^ depth.val ≤ index.val)) ⦄ := by
  have index_bits : params.FXMSS_INDEX_BITS.val = 32 := by simp [params.FXMSS_INDEX_BITS]
  unfold signature.index_fits_depth
  simp only [lift, bind_ok]
  split
  · rename_i deep
    have : 32 ≤ depth.val := by scalar_tac
    simp only [WP.spec_ok]
    simp; omega
  · rename_i shallow
    have shallow_value : depth.val < 32 := by scalar_tac
    have wide : (core.convert.num.FromU32U8.from depth).val = depth.val := by simp
    step as ⟨ limit, limit_is, limit_bits ⟩
    have limit_value : limit.val = 2 ^ depth.val := by
      rw [limit_is, wide, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by omega) shallow_value)
    simp only [decide_eq_decide]
    constructor
    · intro below
      have : index.val < limit.val := below
      omega
    · intro fits
      have : index.val < limit.val := by omega
      exact this

/-! ## Where the parts of a signature are -/

theorem indicator_size : params.INDICATOR_SIZE_BYTES.val = 1 := by simp [params.INDICATOR_SIZE_BYTES]
theorem randomizer_size : params.RANDOMIZER_SIZE_BYTES.val = 16 := by
  simp [params.RANDOMIZER_SIZE_BYTES, params.HASH_SIZE_BYTES]
theorem counter_size : params.WOTS_C_COUNTER_SIZE_BYTES.val = 2 := by simp [params.WOTS_C_COUNTER_SIZE_BYTES]
theorem root_height : params.FXMSS_HEIGHT.val = 255 := by simp [params.FXMSS_HEIGHT]

theorem chains_size_spec : params.WOTS_C_CHAINS_SIZE_BYTES ⦃ size => size.val = 512 ⦄ := by
  have chain_count : params.WOTS_C_CHAIN_COUNT.val = 32 := by simp [params.WOTS_C_CHAIN_COUNT]
  have hash_bytes := hash_size
  unfold params.WOTS_C_CHAINS_SIZE_BYTES
  apply WP.spec_mono (Usize.mul_spec (by rw [chain_count, hash_bytes]; scalar_tac))
  intro size size_is
  rw [size_is, chain_count, hash_bytes]

theorem leaf_index_offset_spec : params.LEAF_INDEX_OFFSET ⦃ offset => offset.val = 17 ⦄ := by
  have indicator := indicator_size
  have randomizer := randomizer_size
  unfold params.LEAF_INDEX_OFFSET
  step as ⟨ offset, offset_is ⟩
  omega

theorem wots_c_signature_size_spec : params.WOTS_C_SIGNATURE_SIZE_BYTES ⦃ size => size.val = 514 ⦄ := by
  have counter := counter_size
  unfold params.WOTS_C_SIGNATURE_SIZE_BYTES
  apply WP.spec_bind chains_size_spec
  intro chains chains_is
  step as ⟨ size, size_is ⟩
  omega

theorem shortest_tree_part_spec : params.FXMSS_SIGNATURE_SIZE_MIN_BYTES ⦃ size => size.val = 530 ⦄ := by
  have hash_bytes := hash_size
  unfold params.FXMSS_SIGNATURE_SIZE_MIN_BYTES
  apply WP.spec_bind wots_c_signature_size_spec
  intro wots wots_is
  step as ⟨ size, size_is ⟩
  omega

theorem longest_tree_part_spec : params.FXMSS_SIGNATURE_SIZE_MAX_BYTES ⦃ size => size.val = 4594 ⦄ := by
  have hash_bytes := hash_size
  have levels : (UScalar.cast .Usize params.FXMSS_HEIGHT).val = 255 := by
    rw [UScalar.cast_val_eq, root_height]
    exact Nat.mod_eq_of_lt (by have := (255#usize : Std.Usize).hBounds; simpa using this)
  obtain ⟨path, path_is, path_value⟩ := value_of_spec (Usize.mul_spec (x := params.HASH_SIZE_BYTES)
    (y := UScalar.cast .Usize params.FXMSS_HEIGHT) (by rw [hash_bytes, levels]; scalar_tac))
  rw [hash_bytes, levels] at path_value
  unfold params.FXMSS_SIGNATURE_SIZE_MAX_BYTES
  simp only [lift, bind_ok, path_is]
  apply WP.spec_bind wots_c_signature_size_spec
  intro wots wots_is
  step as ⟨ size, size_is ⟩
  omega

theorem shortest_signature_spec : params.SHRINCS_SF_SIGNATURE_SIZE_MIN_BYTES ⦃ size => size.val = 548 ⦄ := by
  have indicator := indicator_size
  have randomizer := randomizer_size
  unfold params.SHRINCS_SF_SIGNATURE_SIZE_MIN_BYTES
  step as ⟨ header, header_is ⟩
  apply WP.spec_bind (leaf_index_size_spec 1#u8)
  intro index index_is
  have index_value : index.val = 1 := by rw [index_is]; simp [leafIndexSize]
  step as ⟨ before, before_is ⟩
  apply WP.spec_bind shortest_tree_part_spec
  intro fxmss fxmss_is
  step as ⟨ size, size_is ⟩
  omega

theorem longest_signature_spec : params.SHRINCS_SF_SIGNATURE_SIZE_MAX_BYTES ⦃ size => size.val = 4615 ⦄ := by
  have indicator := indicator_size
  have randomizer := randomizer_size
  unfold params.SHRINCS_SF_SIGNATURE_SIZE_MAX_BYTES params.MAX_LEAF_INDEX_SIZE_BYTES
  step as ⟨ header, header_is ⟩
  apply WP.spec_bind (leaf_index_size_spec params.FXMSS_HEIGHT)
  intro index index_is
  have index_value : index.val = 4 := by rw [index_is, root_height]; simp [leafIndexSize]
  step as ⟨ before, before_is ⟩
  apply WP.spec_bind longest_tree_part_spec
  intro fxmss fxmss_is
  step as ⟨ size, size_is ⟩
  omega

/-- A slice of known length read as an array. -/
theorem array_of_slice (N : Std.Usize) (range : Slice Std.U8) (same : range.length = N.val) :
    ∃ array, core.array.TryFromSharedArraySlice.try_from N range = ok (core.result.Result.Ok array) ∧
      array.val = range.val := by
  have range_length : range.len = N := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    exact same
  refine ⟨.from range.val (by have : range.val.length = range.length := rfl; omega), ?_, Array.from_val _ _⟩
  simp only [core.array.TryFromSharedArraySlice.try_from, range_length, ↓reduceDIte]

theorem two_bytes_joined (low high : BitVec 8) :
    (BitVec.fromLEBytes [low, high]).toNat = 256 * high.toNat + low.toNat := by
  have low_small : low.toNat < 2 ^ 8 := low.isLt
  have high_small : high.toNat < 2 ^ 8 := high.isLt
  have joined := Nat.two_pow_add_eq_or_of_lt low_small high.toNat
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  norm_num
  rw [Nat.mod_eq_of_lt (show high.toNat < 256 by omega), Nat.mod_eq_of_lt (show low.toNat < 65536 by omega),
    Nat.mod_eq_of_lt (show high.toNat * 256 < 65536 by omega),
    Nat.lor_comm, show high.toNat * 256 = 2 ^ 8 * high.toNat by ring, ← joined]

/-- Two bytes read as a number, most significant first. -/
theorem two_bytes_number (high low : Std.U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [high, low])).val = 256 * high.val + low.val := by
  have reversed : (List.map U8.bv (Array.make 2#usize [high, low]).val).reverse = [low.bv, high.bv] := by
    rw [Array.make_val]
    rfl
  obtain ⟨number, number_is, bits⟩ := value_of_spec
    (core.num.U16.from_be_bytes.step_spec (Array.make 2#usize [high, low]))
  have same_number : core.num.U16.from_be_bytes (Array.make 2#usize [high, low]) = number := by simpa [lift] using number_is
  have worth : number.val = (BitVec.fromLEBytes (List.map U8.bv (Array.make 2#usize [high, low]).val).reverse).toNat := by
    rw [show number.val = number.bv.toNat from rfl, bits, BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast]
  rw [same_number, worth, congrArg (fun bytes => (BitVec.fromLEBytes bytes).toNat) reversed, two_bytes_joined]
  rfl

theorem number_of_two_bytes (high low : Nat) (high_small : high < 256) (low_small : low < 256) :
    bigEndian 2 (256 * high + low) = [high, low] := by
  have first : (256 * high + low) / 256 % 256 = high := by omega
  have second : (256 * high + low) % 256 = low := by omega
  simp [bigEndian, List.range, List.range.loop, first, second]

/-! ## The decoding -/

/-- What `shrincs_verify` asks of a stateful signature before any hash. -/
def WellFormed (bytes : List Nat) (leafHeight : Nat) : Prop :=
  let leafDepth := 255 - leafHeight
  let indexSize := leafIndexSize leafDepth
  548 ≤ bytes.length ∧ bytes.length ≤ 4615 ∧
    ¬ (leafDepth < 32 ∧ 2 ^ leafDepth ≤ fromBytes (slice bytes 17 (17 + indexSize))) ∧
    bytes.length = 17 + indexSize + 514 + leafDepth * 16

/-- The parts of a stateful signature, where the BIP cuts them. -/
def CutAsTheBip (bytes : List Nat) (leafHeight : Nat) (view : signature.StatefulSignature) : Prop :=
  view.leaf.height.val = leafHeight ∧
    view.leaf.index.val = fromBytes (slice bytes 17 (17 + leafIndexSize (255 - leafHeight))) ∧
    byteValues view.randomizer.val = slice bytes 1 17 ∧
    wotsCSignatureBytes view.wots = slice (bytes.drop (17 + leafIndexSize (255 - leafHeight))) 0 514 ∧
    byteValues view.authentication_path.val = (bytes.drop (17 + leafIndexSize (255 - leafHeight))).drop 514 ∧
    view.authentication_path.length = 16 * (255 - leafHeight)

section
variable {bytes : List Nat} {leafHeight : Nat} {view : signature.StatefulSignature} (cut : CutAsTheBip bytes leafHeight view)
include cut

theorem CutAsTheBip.height : view.leaf.height.val = leafHeight := cut.1
theorem CutAsTheBip.index : view.leaf.index.val = fromBytes (slice bytes 17 (17 + leafIndexSize (255 - leafHeight))) := cut.2.1
theorem CutAsTheBip.randomizer : byteValues view.randomizer.val = slice bytes 1 17 := cut.2.2.1
theorem CutAsTheBip.wots : wotsCSignatureBytes view.wots = slice (bytes.drop (17 + leafIndexSize (255 - leafHeight))) 0 514 := cut.2.2.2.1
theorem CutAsTheBip.path : byteValues view.authentication_path.val = (bytes.drop (17 + leafIndexSize (255 - leafHeight))).drop 514 := cut.2.2.2.2.1
theorem CutAsTheBip.path_length : view.authentication_path.length = 16 * (255 - leafHeight) := cut.2.2.2.2.2

end

/-- **`decode_stateful` refuses what the BIP refuses, and cuts the rest where it does.** -/
theorem decode_stateful_spec (leafHeight : Std.U8) (signatureBytes : Slice Std.U8) :
    signature.decode_stateful leafHeight signatureBytes ⦃ result =>
      match result with
      | core.result.Result.Ok (signature.SignatureView.Stateful view) =>
        WellFormed (byteValues signatureBytes.val) leafHeight.val ∧
          CutAsTheBip (byteValues signatureBytes.val) leafHeight.val view
      | core.result.Result.Ok (signature.SignatureView.Stateless _) => False
      | core.result.Result.Err _ => ¬ WellFormed (byteValues signatureBytes.val) leafHeight.val ⦄ := by
  have bytes_length := byteValues_length signatureBytes.val
  have same_length : signatureBytes.val.length = signatureBytes.length := rfl
  have height := root_height
  have height_small : leafHeight.val ≤ 255 := by scalar_tac
  unfold signature.decode_stateful
  dsimp only
  apply WP.spec_bind shortest_signature_spec
  intro shortest shortest_is
  apply WP.spec_bind longest_signature_spec
  intro longest longest_is
  split
  · rename_i too_short
    have : signatureBytes.length < 548 := by
      have : (Slice.len signatureBytes).val < shortest.val := too_short
      simp only [Slice.len_val] at this
      omega
    simp only [WP.spec_ok, WellFormed]
    omega
  split
  · rename_i _ too_long
    have : 4615 < signatureBytes.length := by
      have : longest.val < (Slice.len signatureBytes).val := too_long
      simp only [Slice.len_val] at this
      omega
    simp only [WP.spec_ok, WellFormed]
    omega
  rename_i long_enough short_enough
  have low : 548 ≤ signatureBytes.length := by
    have : ¬ (Slice.len signatureBytes).val < shortest.val := long_enough
    simp only [Slice.len_val] at this
    omega
  have high : signatureBytes.length ≤ 4615 := by
    have : ¬ longest.val < (Slice.len signatureBytes).val := short_enough
    simp only [Slice.len_val] at this
    omega
  step as ⟨ depth, depth_is ⟩
  have depth_value : depth.val = 255 - leafHeight.val := by omega
  apply WP.spec_bind (leaf_index_size_spec depth)
  intro indexSize indexSize_is
  rw [depth_value] at indexSize_is
  have index_short : indexSize.val ≤ 4 := by rw [indexSize_is, leafIndexSize]; omega
  apply WP.spec_bind leaf_index_offset_spec
  intro indexOffset indexOffset_is
  step as ⟨ counterOffset, counterOffset_is ⟩
  apply WP.spec_bind (read_range signatureBytes indexOffset counterOffset (by omega) (by omega))
  rintro indexBytes ⟨indexBytes_length, indexBytes_are⟩
  apply WP.spec_bind (decode_leaf_index_spec indexBytes (by omega))
  intro leafIndex leafIndex_is
  have leafIndex_value : leafIndex.val
      = fromBytes (slice (byteValues signatureBytes.val) 17 (17 + leafIndexSize (255 - leafHeight.val))) := by
    rw [leafIndex_is, indexBytes_are, slice, indexOffset_is, counterOffset_is, indexOffset_is, indexSize_is]
  apply WP.spec_bind (index_fits_depth_spec leafIndex depth)
  intro fits fits_is
  split
  swap
  · rename_i does_not_fit
    have too_high : depth.val < 32 ∧ 2 ^ depth.val ≤ leafIndex.val := by
      by_contra fine
      exact does_not_fit (by rw [fits_is]; exact decide_eq_true fine)
    rw [depth_value, leafIndex_value] at too_high
    simp only [WP.spec_ok, WellFormed]
    exact fun well_formed => well_formed.2.2.1 too_high
  rename_i does_fit
  have not_too_high : ¬ (depth.val < 32 ∧ 2 ^ depth.val ≤ leafIndex.val) := by
    rw [fits_is] at does_fit
    exact of_decide_eq_true does_fit
  rw [depth_value, leafIndex_value] at not_too_high
  have counter := counter_size
  have hash_bytes := hash_size
  step as ⟨ chainsOffset, chainsOffset_is ⟩
  apply WP.spec_bind chains_size_spec
  intro chainsSize chainsSize_is
  step as ⟨ pathOffset, pathOffset_is ⟩
  simp only [lift, bind_ok]
  have levels : (core.convert.num.FromUsizeU8.from depth).val = 255 - leafHeight.val := by simpa using depth_value
  apply WP.spec_bind (Usize.mul_spec (by rw [levels, hash_bytes]; scalar_tac))
  intro pathSize pathSize_is
  rw [levels, hash_bytes] at pathSize_is
  step as ⟨ expected, expected_is ⟩
  have expected_value : expected.val = 17 + leafIndexSize (255 - leafHeight.val) + 514 + (255 - leafHeight.val) * 16 := by
    omega
  split
  · rename_i other_length
    have different : signatureBytes.length ≠ expected.val := by
      intro same
      have : Slice.len signatureBytes = expected := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same)
      simp [this] at other_length
    simp only [WP.spec_ok, WellFormed]
    omega
  rename_i exact_length
  have same_as_expected : signatureBytes.length = expected.val := by
    simpa using exact_length
  have well_formed : WellFormed (byteValues signatureBytes.val) leafHeight.val := by
    unfold WellFormed
    exact ⟨by omega, by omega, not_too_high, by omega⟩
  have indicator := indicator_size
  apply WP.spec_bind (read_range signatureBytes params.INDICATOR_SIZE_BYTES indexOffset (by omega) (by omega))
  rintro randomizerBytes ⟨randomizerBytes_length, randomizerBytes_are⟩
  obtain ⟨randomizer, randomizer_is, randomizer_value⟩ := array_of_slice 16#usize randomizerBytes
    (by rw [randomizerBytes_length]; simp; omega)
  simp only [randomizer_is, bind_ok]
  apply WP.spec_bind (read_range signatureBytes chainsOffset pathOffset (by omega) (by omega))
  rintro chainsBytes ⟨chainsBytes_length, chainsBytes_are⟩
  obtain ⟨chainValues, chainValues_are, chainValues_value⟩ := array_of_slice 512#usize chainsBytes
    (by rw [chainsBytes_length]; simp; omega)
  simp only [chainValues_are, bind_ok]
  obtain ⟨high, high_is, high_value⟩ := byte_read signatureBytes counterOffset (by omega)
  simp only [high_is, bind_ok]
  step as ⟨ lowOffset, lowOffset_is ⟩
  obtain ⟨low, low_is, low_value⟩ := byte_read signatureBytes lowOffset (by omega)
  simp only [low_is, bind_ok]
  apply WP.spec_bind (read_range signatureBytes pathOffset (Slice.len signatureBytes) (by rw [Slice.len_val]; omega)
    (by rw [Slice.len_val]))
  rintro path ⟨path_length, path_are⟩
  rw [Slice.len_val] at path_length path_are
  simp only [WP.spec_ok]
  -- The bytes after the leaf index.
  set bytes := byteValues signatureBytes.val with bytes_are
  set start := 17 + leafIndexSize (255 - leafHeight.val) with start_is
  have start_at : counterOffset.val = start := by omega
  have inside : start + 2 ≤ bytes.length := by omega
  have two_bytes : (bytes.drop start).take 2 = [high.val, low.val] := by
    have first : (bytes.drop start)[0]? = some high.val := by
      rw [List.getElem?_drop, Nat.add_zero, high_value, start_at, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have second : (bytes.drop start)[1]? = some low.val := by
      rw [List.getElem?_drop, low_value, lowOffset_is, start_at, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    match rest_is : bytes.drop start with
    | [] => rw [rest_is] at first; cases first
    | [_] => rw [rest_is] at second; cases second
    | firstByte :: secondByte :: others =>
      rw [rest_is] at first second
      simp only [List.getElem?_cons_zero, Option.some.injEq] at first
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at second
      rw [first, second]
      rfl
  refine ⟨well_formed, ⟨rfl, leafIndex_value, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [randomizer_value, randomizerBytes_are, slice, indicator, indexOffset_is]
  · rw [wotsCSignatureBytes]
    dsimp only
    rw [two_bytes_number, number_of_two_bytes _ _ (by scalar_tac) (by scalar_tac), chainValues_value, chainsBytes_are,
      slice, List.drop_zero, show 514 - 0 = 2 + 512 by omega, List.take_add, two_bytes, List.drop_drop]
    congr 2
    · omega
    · congr 1
      omega
  · dsimp only
    rw [path_are, List.take_of_length_le (by rw [List.length_drop]; omega), List.drop_drop]
    congr 1
    omega
  · dsimp only
    omega

end ShrincsProofs.Rust.Signature
