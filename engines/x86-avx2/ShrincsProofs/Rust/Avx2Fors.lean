/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key that a FORS signature gives, on the AVX2 engine: eight trees climb side by side, then the two that are
left. Functions of `src/avx2_tweakable.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Keys
import ShrincsProofs.Rust.Chunks
import ShrincsProofs.Rust.StatelessAddresses
import ShrincsProofs.Rust.WholeForests

open Aeneas Aeneas.Std Result ControlFlow
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Values
  ShrincsProofs.Rust.Avx2Hashes
open ShrincsProofs.Rust.Loops ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Avx2Heads ShrincsProofs.Rust.Avx2Walk
open ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Avx2Lists
  ShrincsProofs.Rust.Avx2Keys
open ShrincsProofs.Rust.WholeForests ShrincsProofs.Rust.Tails ShrincsProofs.Rust.Sha256

namespace ShrincsProofs.Rust.Avx2Fors

open bitcoin2050_shrincs

/-- The index of the leaf of a tree. -/
def numberIn (indexes : Array Std.U32 10#usize) (tree : Nat) : Nat := (indexes.val.map (·.val)).getD tree 0

/-- What the signature holds of a tree: the secret of its leaf, then the nodes beside the way up. -/
def treeValue (trees : Array (Array Value 14#usize) 10#usize) (tree height : Nat) : List Nat :=
  ((trees.val[tree]?).bind fun values => (values.val[height]?).map outputValues).getD []

/-- The group of the nodes at one height, from the index of each. -/
theorem group_of_nodes_spec (start : HashWords) (from_ : avx2_hashes.Start)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start) (w0 w1 w2 w3 w4 : Std.U32) (first : List Nat)
    (first_is : wordBytes [w0.bv, w1.bv, w2.bv, w3.bv] = first) (height : Std.U32) (small : height.val < 2 ^ 16)
    (indexes : Avx2.Register) :
    ∃ heads group shifted, avx2_tweakable.group_of_nodes from_ (Array.make 5#usize [w0, w1, w2, w3, w4]) height indexes
      = ok group ∧
      avx2_vectors.low_halves_raised indexes = ok shifted ∧ (∀ lane, (heads lane).length = 5)
        ∧ ReadyFor start heads group ∧
      ∀ lane, lane < 8 → first ++ (bigEndian 2 height.val ++ bigEndian 4 (Avx2.dword indexes lane).toNat)
        = wordBytes (heads lane) ++ halfWordBytes (highHalf (Avx2.dword shifted lane)) := by
  obtain ⟨r0, r0_is, e0⟩ := value_of_spec (repeated_each w0)
  obtain ⟨r1, r1_is, e1⟩ := value_of_spec (repeated_each w1)
  obtain ⟨r2, r2_is, e2⟩ := value_of_spec (repeated_each w2)
  obtain ⟨r3, r3_is, e3⟩ := value_of_spec (repeated_each w3)
  obtain ⟨raised, raised_is, raised_value⟩ := raised_spec height small
  obtain ⟨r4, r4_is, e4⟩ := value_of_spec (repeated_each raised)
  obtain ⟨halves, halves_is, halves_each⟩ := value_of_spec (high_halves_each indexes)
  obtain ⟨sum, sum_is, sum_each⟩ := value_of_spec (sum_each r4 halves)
  obtain ⟨shifted, shifted_is, shifted_each⟩ := value_of_spec (low_halves_raised_each indexes)
  let heads (lane : Nat) : List Word := [w0.bv, w1.bv, w2.bv, w3.bv, Avx2.dword sum lane]
  obtain ⟨group, group_is, ready⟩ := value_of_spec
    (group_is_ready start from_ (Array.make 5#usize [r0, r1, r2, r3, sum])
    heads start_is fun t low => by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact fun _ _ => rfl)
  refine ⟨heads, group, shifted, ?_, shifted_is, fun _ => rfl, ready, fun lane inside => ?_⟩
  · unfold avx2_tweakable.group_of_nodes
    simp only [array_read (Array.make 5#usize [w0, w1, w2, w3, w4]) 0#usize w0 rfl,
      array_read (Array.make 5#usize [w0, w1, w2, w3, w4]) 1#usize w1 rfl,
      array_read (Array.make 5#usize [w0, w1, w2, w3, w4]) 2#usize w2 rfl,
      array_read (Array.make 5#usize [w0, w1, w2, w3, w4]) 3#usize w3 rfl, r0_is, r1_is, r2_is, r3_is, raised_is, r4_is,
      halves_is, sum_is, bind_ok, group_is]
  · have index_small := (Avx2.dword indexes lane).isLt
    have half := halves_each lane inside
    have shifted_here := shifted_each lane inside
    dsimp only at half shifted_here
    generalize Avx2.dword indexes lane = index at index_small half shifted_here ⊢
    have last : (Avx2.dword sum lane).toNat = height.val * 2 ^ 16 + index.toNat / 2 ^ 16 := by
      have raised_nat : raised.bv.toNat = height.val * 2 ^ 16 := raised_value
      rw [sum_each lane inside]
      dsimp only
      rw [e4 lane inside, half, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        raised_nat]
      omega
    have low_half : (highHalf (Avx2.dword shifted lane)).toNat = index.toNat % 2 ^ 16 := by
      rw [shifted_here, highHalf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq]
      omega
    have whole : bigEndian 4 index.toNat = bigEndian 2 (index.toNat / 2 ^ 16) ++ bigEndian 2 (index.toNat % 2 ^ 16) :=
      by
      rw [← bigEndian_halves _ _ (by omega) (by omega)]
      congr 1
      omega
    change _ = wordBytes ([w0.bv, w1.bv, w2.bv, w3.bv] ++ [Avx2.dword sum lane]) ++ _
    rw [wordBytes_append, first_is, halfWordBytes, low_half, whole]
    simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, last,
      bigEndian_halves _ _ (show index.toNat / 2 ^ 16 < 2 ^ 16 by omega) small,
      List.append_assoc, List.append_nil]

theorem load_indexes_spec (self : avx2_tweakable.Trees) (trees : Array Std.Usize 8#usize) (tree : Nat → Nat)
    (lanes : Lanes trees tree 10) :
    avx2_tweakable.Trees.load_indexes self trees ⦃ indexes => ∀ lane, lane < 8 →
      (Avx2.dword indexes lane).toNat = numberIn self.leaf_indexes (tree lane) ⦄ := by
  unfold avx2_tweakable.Trees.load_indexes avx2_tweakable.Trees.load_indexes_loop
  refine WP.spec_bind (filled_places (length := 8#usize) _ 8 (Nat.le_refl _) (fun lane (index : Std.U32) =>
    index.val = numberIn self.leaf_indexes (tree lane)) _ ?_ ?_) fun words are => WP.spec_mono (load_words_each words)
      fun register each lane low => ?_
  · intro now lane more
    obtain ⟨inside, number, there, number_value⟩ := lanes lane.val more
    obtain ⟨index, index_there⟩ := there_is self.leaf_indexes (tree lane.val) inside
    obtain ⟨old, old_there⟩ := there_is now lane.val (by simpa using more)
    refine ⟨index, ?_, fun next next_is => ?_⟩
    · rw [numberIn, List.getD_eq_getElem?_getD, List.getElem?_map, index_there]; rfl
    · have below : lane < 8#usize := more
      rw [← number_value] at index_there
      simp only [avx2_tweakable.Trees.load_indexes_loop.body, lanes_are, below, ite_true, array_read trees lane _ there,
        array_read self.leaf_indexes number _ index_there, array_write now lane _ index old_there, next_is, bind_ok]
  · intro now lane none
    have past : ¬ lane < 8#usize := none
    simp only [avx2_tweakable.Trees.load_indexes_loop.body, lanes_are, past, ite_false]
  · obtain ⟨index, there, index_value⟩ := are lane low
    rw [each lane low]
    dsimp only
    rw [List.getD_eq_getElem?_getD, there, ← index_value]
    rfl

theorem load_values_of_trees (self : avx2_tweakable.Trees) (trees : Array Std.Usize 8#usize) (tree : Nat → Nat)
    (lanes : Lanes trees tree 10) (height : Std.Usize) (low : height.val < 14) :
    avx2_tweakable.Trees.load_values self trees height ⦃ loaded => ∀ lane, lane < 8 →
      valueAt loaded lane = treeValue self.values (tree lane) height.val ⦄ := by
  have read (lane : Std.Usize) (small : lane.val < 8) : ∃ number values value,
    Array.index_usize trees lane = ok number ∧
      Array.index_usize self.values number = ok values ∧ Array.index_usize values height = ok value ∧
      outputValues value = treeValue self.values (tree lane.val) height.val := by
    obtain ⟨inside, number, there, number_value⟩ := lanes lane.val small
    obtain ⟨values, values_there⟩ := there_is self.values (tree lane.val) inside
    obtain ⟨value, value_there⟩ := there_is values height.val low
    refine ⟨number, values, value, array_read _ _ _ there, array_read _ _ _ (by rw [number_value]; exact values_there),
      array_read _ _ _ value_there, ?_⟩
    rw [treeValue, values_there, Option.bind_some, value_there]
    rfl
  obtain ⟨n0, l0, v0, n0_is, l0_is, v0_is, e0⟩ := read 0#usize (by decide)
  obtain ⟨n1, l1, v1, n1_is, l1_is, v1_is, e1⟩ := read 1#usize (by decide)
  obtain ⟨n2, l2, v2, n2_is, l2_is, v2_is, e2⟩ := read 2#usize (by decide)
  obtain ⟨n3, l3, v3, n3_is, l3_is, v3_is, e3⟩ := read 3#usize (by decide)
  obtain ⟨n4, l4, v4, n4_is, l4_is, v4_is, e4⟩ := read 4#usize (by decide)
  obtain ⟨n5, l5, v5, n5_is, l5_is, v5_is, e5⟩ := read 5#usize (by decide)
  obtain ⟨n6, l6, v6, n6_is, l6_is, v6_is, e6⟩ := read 6#usize (by decide)
  obtain ⟨n7, l7, v7, n7_is, l7_is, v7_is, e7⟩ := read 7#usize (by decide)
  unfold avx2_tweakable.Trees.load_values
  simp only [n0_is, n1_is, n2_is, n3_is, n4_is, n5_is, n6_is, n7_is, l0_is, l1_is, l2_is, l3_is, l4_is, l5_is, l6_is,
    l7_is,
    v0_is, v1_is, v2_is, v3_is, v4_is, v5_is, v6_is, v7_is, bind_ok]
  refine WP.spec_mono (load_values_spec _) fun loaded are lane small => ?_
  rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (are 0 small v0 rfl).trans e0
  · exact (are 1 small v1 rfl).trans e1
  · exact (are 2 small v2 rfl).trans e2
  · exact (are 3 small v3 rfl).trans e3
  · exact (are 4 small v4 rfl).trans e4
  · exact (are 5 small v5 rfl).trans e5
  · exact (are 6 small v6 rfl).trans e6
  · exact (are 7 small v7 rfl).trans e7

theorem tree_values_is : whole_constructions.FORS_TREE_VALUES = ok 14#usize := by
  have height : (UScalar.cast .Usize 13#u32 : Std.Usize) = 13#usize := by scalar_tac
  obtain ⟨more, more_is, more_value⟩ := next_index 13#usize 14#usize (by decide)
  simp only [whole_constructions.FORS_TREE_VALUES, params.SPHX_FORS_HEIGHT, lift, bind_ok, height, more_is]
  exact congrArg ok (by scalar_tac)

theorem climb_spec (self : avx2_tweakable.Trees) (start : HashWords) (from_ : avx2_hashes.Start)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start) (w0 w1 w2 w3 w4 : Std.U32) (first : List Nat)
    (first_is : wordBytes [w0.bv, w1.bv, w2.bv, w3.bv] = first) (trees : Array Std.Usize 8#usize) (tree : Nat → Nat)
    (lanes : Lanes trees tree 10) :
    avx2_tweakable.Trees.climb self from_ (Array.make 5#usize [w0, w1, w2, w3, w4]) trees ⦃ roots => ∀ lane, lane < 8 →
      (roots.val[lane]?).map outputValues = some (grown start first (numberIn self.leaf_indexes (tree lane))
        (treeValue self.values (tree lane)) 14) ⦄ := by
  obtain ⟨indexes, indexes_is, indexes_are⟩ := value_of_spec (load_indexes_spec self trees tree lanes)
  obtain ⟨secrets, secrets_is, secrets_are⟩ :=
    value_of_spec (load_values_of_trees self trees tree lanes 0#usize (by decide))
  obtain ⟨heads, leaves, shifted, leaves_is, shifted_is, five, ready, addresses⟩ :=
    group_of_nodes_spec start from_ start_is
    w0 w1 w2 w3 w4 first first_is 0#u32 (by decide) indexes
  obtain ⟨nodes, nodes_is, nodes_are⟩ := value_of_spec
    (hash_of_one start heads five leaves ready shifted secrets _ addresses)
  unfold avx2_tweakable.Trees.climb
  simp only [indexes_is, secrets_is, leaves_is, shifted_is, nodes_is, bind_ok]
  refine WP.spec_bind (Pₘ := fun nodes => ∀ lane, lane < 8 → valueAt nodes lane = grown start first
    (numberIn self.leaf_indexes (tree lane)) (treeValue self.values (tree lane)) 14) ?_ fun nodes are =>
      WP.spec_mono (store_values_spec nodes) fun roots roots_are lane low => by rw [roots_are lane low, are lane low]
  unfold avx2_tweakable.Trees.climb_loop
  apply loop.spec_decr_nat (fun current => 14 - current.2.2.2.val) (fun current => 1 ≤ current.2.2.2.val ∧
    current.2.2.2.val ≤ 14 ∧ current.2.2.1.val + 1 = current.2.2.2.val ∧ ∀ lane, lane < 8 →
      (Avx2.dword current.1 lane).toNat = numberIn self.leaf_indexes (tree lane) / 2 ^ (current.2.2.2.val - 1) ∧
      valueAt current.2.1 lane = grown start first (numberIn self.leaf_indexes (tree lane))
        (treeValue self.values (tree lane)) current.2.2.2.val)
  · rintro ⟨indexes, nodes, height, place⟩ ⟨some_height, small, height_is, known⟩
    dsimp only at some_height small height_is known ⊢
    unfold avx2_tweakable.Trees.climb_loop.body
    by_cases more : place.val < 14
    · have below : place < 14#usize := more
      obtain ⟨above, above_is, above_value⟩ := value_of_spec (U32.add_spec (x := height) (y := 1#u32) (by scalar_tac))
      have above_value : above.val = place.val := above_value.trans height_is
      obtain ⟨siblings, siblings_is, siblings_are⟩ :=
        value_of_spec (load_values_of_trees self trees tree lanes place more)
      obtain ⟨odd, odd_is, odd_each⟩ := value_of_spec (is_odd_each indexes)
      obtain ⟨lefts, lefts_is, lefts_are⟩ := value_of_spec (selected_each odd siblings nodes _ odd_each)
      obtain ⟨rights, rights_is, rights_are⟩ := value_of_spec (selected_each odd nodes siblings _ odd_each)
      obtain ⟨halves, halves_is, halves_each⟩ := value_of_spec (halved_each indexes)
      obtain ⟨heads, parents, shifted, parents_is, shifted_is, five, ready, addresses⟩ :=
        group_of_nodes_spec start from_
        start_is w0 w1 w2 w3 w4 first first_is above (by omega) halves
      obtain ⟨hashed, hashed_is, hashed_are⟩ :=
        value_of_spec (hash_of_two start heads five parents ready shifted lefts rights _
        addresses)
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have next_value : next.val = place.val + 1 := next_value
      simp only [tree_values_is, below, ite_true, above_is, siblings_is, odd_is, lefts_is, rights_is, halves_is,
        parents_is,
        shifted_is, hashed_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, by omega, by omega, fun lane low => ?_⟩, by omega⟩
      obtain ⟨index_is, node_is⟩ := known lane low
      have half_is : (Avx2.dword halves lane).toNat = numberIn self.leaf_indexes (tree lane) / 2 ^ place.val := by
        rw [halves_each lane low, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, index_is, Nat.div_div_eq_div_mul,
          ← Nat.pow_add, show place.val - 1 + 1 = place.val by omega]
      refine ⟨by rw [half_is, next_value]; rfl, ?_⟩
      have children : valueAt lefts lane ++ valueAt rights lane = orderedChildren
          (numberIn self.leaf_indexes (tree lane) / 2 ^ (place.val - 1)) (valueAt nodes lane) (valueAt siblings lane) :=
            by
        have bit : (Avx2.dword indexes lane).getLsbD 0
            = decide (numberIn self.leaf_indexes (tree lane) / 2 ^ (place.val - 1) % 2 = 1) := by
          rw [← index_is, BitVec.getLsbD, Nat.testBit_zero]
        rw [valueAt, valueAt, lefts_are lane low, rights_are lane low, bit, orderedChildren]
        by_cases even : numberIn self.leaf_indexes (tree lane) / 2 ^ (place.val - 1) % 2 = 0
        · simp [even, valueAt]
        · simp [show numberIn self.leaf_indexes (tree lane) / 2 ^ (place.val - 1) % 2 = 1 by omega, valueAt]
      rw [hashed_are lane low, children, next_value, grown, oneHeight, hashedAt, ite_eq_right (by omega), half_is,
        above_value,
        node_is, siblings_are lane low]
    · have past : ¬ place < 14#usize := more
      simp only [tree_values_is, past, ite_false, bind_ok, WP.spec_ok]
      intro lane low
      rw [(known lane low).2, show place.val = 14 by omega]
  · refine ⟨Nat.le_refl _, by change 1 ≤ 14; decide, rfl, fun lane low => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [indexes_are lane low]
      exact (Nat.div_one _).symm
    · dsimp only
      rw [nodes_are lane low, secrets_are lane low, indexes_are lane low]
      change _ = oneHeight start first _ _ 0 (treeValue self.values (tree lane) 0)
      rw [oneHeight, hashedAt, ite_eq_left rfl, Nat.pow_zero, Nat.div_one]
      rfl

theorem forest_run_spec (asked : whole_constructions.ForsKeyFromSignature) (from_ : avx2_hashes.Start)
    (state : Array Std.U32 8#usize) (start_is : ∀ place, place < 8 → stateAt from_.state place = hashWordsOf state) :
    avx2_tweakable.ForsKeyFromSignature.run asked from_ state ⦃ result => result.1.val = 143 ∧
      ∃ output, result.2 = { asked with output } ∧ byteValues output.val
        = keyOfForest (hashWordsOf state) (addressValues asked.nodes_address) (addressValues asked.roots_address)
          (numberIn asked.leaf_indexes) (treeValue asked.trees) ⦄ := by
  have ten : params.SPHX_FORS_COUNT = 10#usize := by simp only [global_simps]
  let root (tree : Nat) := grown (hashWordsOf state) ((addressValues asked.nodes_address).take 16)
    (numberIn asked.leaf_indexes tree) (treeValue asked.trees tree) 14
  obtain ⟨w0, w1, w2, w3, w4, words_are, first_bytes, _⟩ := first_words_spec asked.nodes_address
  obtain ⟨roots, roots_is, roots_are⟩ : ∃ roots, avx2_tweakable.ForsKeyFromSignature.run_loop from_
      (Array.make 5#usize [w0, w1, w2, w3, w4]) asked.leaf_indexes asked.trees
      (Array.repeat 10#usize (Array.repeat 16#usize 0#u8)) 0#usize = ok roots ∧
      ∀ tree, tree < 10 → endAt roots.val tree = some (root tree) := by
    apply value_of_spec
    unfold avx2_tweakable.ForsKeyFromSignature.run_loop
    apply loop.spec_decr_nat (fun current => 20 - current.2.val) (fun current => current.2.val < 20 ∧
      ∀ tree, tree < current.2.val → tree < 10 → endAt current.1.val tree = some (root tree))
    · rintro ⟨now, first⟩ ⟨bound, written⟩
      dsimp only at bound written ⊢
      unfold avx2_tweakable.ForsKeyFromSignature.run_loop.body
      rw [ten]
      by_cases more : first.val < 10
      · have below : first < 10#usize := more
        obtain ⟨places, places_is, places_are⟩ :=
          value_of_spec (Avx2Blocks.eight_places_spec first 10#usize more (by scalar_tac))
        have lanes : Lanes places (fun lane => min (first.val + lane) 9) 10 := fun lane low => by
          obtain ⟨number, there, value⟩ := Option.map_eq_some_iff.mp (places_are lane low)
          exact ⟨by dsimp only; omega, number, there, value⟩
        obtain ⟨climbed, climbed_is, climbed_are⟩ := value_of_spec (climb_spec
          { leaf_indexes := asked.leaf_indexes, values := asked.trees } _ from_ start_is w0 w1 w2 w3 w4 _ first_bytes
            places _ lanes)
        have all_places : (Array.to_slice now).length = 10 := by simp
        obtain ⟨after, after_is, same_length, after_are⟩ :=
          value_of_spec (Avx2Blocks.write_hashes_spec (Array.to_slice now)
          first climbed (by omega) (by scalar_tac))
        obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := 8#usize) (by scalar_tac))
        have next_value : next.val = first.val + 8 := next_value
        have back : (Array.from_slice now after).val = after.val := by
          rw [Array.from_slice_val]
          exact same_length.trans all_places
        simp only [below, ite_true, places_is, lift, Array.to_slice_mut, climbed_is, after_is, lanes_are, next_is,
          bind_ok,
          uncurry_apply_pair, WP.spec_ok]
        refine ⟨⟨by omega, fun tree inside low => ?_⟩, by omega⟩
        rw [back, endAt, after_are tree (by omega)]
        by_cases here : first.val ≤ tree ∧ tree < first.val + 8
        · rw [ite_eq_left here, climbed_are (tree - first.val) (by omega)]
          dsimp only
          rw [show min (first.val + (tree - first.val)) 9 = tree by omega]
        · rw [ite_eq_right here]
          have := written tree (by omega) low
          simpa [Array.to_slice, endAt] using this
      · have past : ¬ first < 10#usize := more
        simp only [past, ite_false, WP.spec_ok]
        exact fun tree low => written tree (by omega) low
    · exact ⟨by change (0 : Nat) < 20; decide, fun tree below => absurd below (Nat.not_lt_zero _)⟩
  have given_length : (Array.to_slice roots).val.length = 10 := by simp [Array.to_slice]
  obtain ⟨output, output_is, output_bytes⟩ :=
    value_of_spec (Avx2Alone.compress_values_alone_spec state asked.roots_address
    (Array.to_slice roots) (by change (Array.to_slice roots).val.length < _; omega))
  obtain ⟨blocks, blocks_is, blocks_value⟩ := value_of_spec (Avx2Alone.blocks_of_values_spec 10#usize (by decide))
  obtain ⟨hashes, hashes_is, hashes_value⟩ :=
    value_of_spec (Usize.mul_spec (x := 10#usize) (y := 14#usize) (by scalar_tac))
  have blocks_value : blocks.val = 3 := blocks_value
  have hashes_value : hashes.val = 140 := hashes_value
  obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := hashes) (y := blocks) (by scalar_tac))
  unfold avx2_tweakable.ForsKeyFromSignature.run
  simp only [words_are, roots_is, output_is, tree_values_is, ten, hashes_is, blocks_is, sum_is, lift, bind_ok,
    WP.spec_ok]
  refine ⟨by omega, output, rfl, ?_⟩
  rw [output_bytes, keyOfForest, ends_in_order _ 10 given_length root fun tree low => ?_]
  simpa [Array.to_slice] using roots_are tree low

/-- What the program gives when the key of a whole FORS signature is asked, its trees being cut already. -/
theorem forest_constructed (hashes : tweakable.TweakableHash) (asked : whole_constructions.ForsKeyFromSignature) :
    whole_constructions.TweakableHash.constructs hashes (whole_constructions.Construction.ForsKeyFromSignature asked)
      = ok (false, hashes, whole_constructions.Construction.ForsKeyFromSignature asked) ∨
    ∃ output after, whole_constructions.TweakableHash.constructs hashes
        (whole_constructions.Construction.ForsKeyFromSignature asked)
        = ok (true, after, whole_constructions.Construction.ForsKeyFromSignature { asked with output }) ∧
      after.seeded_state = hashes.seeded_state ∧ EngineCounts.Counted hashes.hashing after.hashing 143 ∧
      byteValues output.val = keyOfForest (hashWordsOf hashes.seeded_state) (addressValues asked.nodes_address)
        (addressValues asked.roots_address) (numberIn asked.leaf_indexes) (treeValue asked.trees) := by
  obtain ⟨start, start_is, start_hash⟩ := value_of_spec (Avx2Rounds.load_spec hashes.seeded_state)
  obtain ⟨⟨compressions, built⟩, run_is, count_is, output, built_is, output_bytes⟩ := value_of_spec
    (forest_run_spec asked start _ start_hash)
  dsimp only at built_is count_is output_bytes
  subst built_is
  have given := constructs_gives hashes (whole_constructions.Construction.ForsKeyFromSignature asked)
    (whole_constructions.Construction.ForsKeyFromSignature { asked with output }) compressions (by
      unfold avx2_tweakable.run
      simp only [start_is, bind_ok, run_is, uncurry_apply_pair, avx2_vectors.clear_registers,
        core.core_arch.x86.avx._mm256_zeroall])
  rcases given with nothing | ⟨after, done, same_state, counted⟩
  · exact Or.inl nothing
  · rw [count_is] at counted
    exact Or.inr ⟨output, after, done, same_state, counted, output_bytes⟩

/-- **The key of a forest, asked of the engine.** When the signature does not hold ten trees, nothing is asked. -/
theorem whole_fors_key_gives (hashes : tweakable.TweakableHash) (signature : trees.ForsSignature)
    (leafIndexes : Array Std.U32 10#usize) (keyPair : wots.WotsTwKeyPair) :
    whole_constructions.TweakableHash.whole_fors_key_from_signature hashes signature leafIndexes keyPair
      = ok (none, hashes) ∨
    ∃ (trees : Array (Array Value 14#usize) 10#usize) (key : Value) (after : tweakable.TweakableHash),
      trees.val = (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).val ∧
      whole_constructions.TweakableHash.whole_fors_key_from_signature hashes signature leafIndexes keyPair
        = ok (some key, after) ∧
      after.seeded_state = hashes.seeded_state ∧ EngineCounts.Counted hashes.hashing after.hashing 143 ∧
      byteValues key.val = keyOfForest (hashWordsOf hashes.seeded_state)
        (forsTreeAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val 0 0)
        (forsRootsAddress keyPair.tree.height.val keyPair.tree.index.val keyPair.keypair_index.val)
        (numberIn leafIndexes) (treeValue trees) := by
  obtain ⟨nodesAddress, nodesAddress_is, nodesAddress_value⟩ := value_of_spec
    (StatelessAddresses.fors_tree_spec keyPair.tree keyPair.keypair_index { height := 0#u32, index := 0#u32 })
  obtain ⟨rootsAddress, rootsAddress_is, rootsAddress_value⟩ := value_of_spec
    (StatelessAddresses.fors_roots_spec keyPair.tree keyPair.keypair_index)
  unfold whole_constructions.TweakableHash.whole_fors_key_from_signature
  simp only [Chunks.as_chunks_is 16#usize signature.bytes (by simp),
    Chunks.as_chunks_is 14#usize (wholeChunks 16#usize signature.bytes) (by simp), nodesAddress_is,
    rootsAddress_is, bind_ok, uncurry_apply_pair, core.array.TryFromSharedArraySlice.try_from]
  by_cases ten : (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).len = 10#usize
  · simp only [ten, ↓reduceDIte, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    set trees : Array (Array Value 14#usize) 10#usize :=
      Array.from (wholeChunks 14#usize (wholeChunks 16#usize signature.bytes)).val _ with trees_are
    let asked : whole_constructions.ForsKeyFromSignature :=
      { nodes_address := nodesAddress, roots_address := rootsAddress, leaf_indexes := leafIndexes, trees,
        output := Array.repeat 16#usize 0#u8 }
    rcases forest_constructed hashes asked with nothing | ⟨key, after, done, same_state, counted, key_is⟩
    · left
      simp only [asked] at nothing
      simp only [nothing, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
      rfl
    · right
      refine ⟨trees, key, after, by simp [trees_are], ?_, same_state, counted, ?_⟩
      · simp only [asked] at done
        simp only [done, bind_ok, uncurry_apply_pair, core.bool.Bool.then_some]
        rfl
      · rw [key_is, nodesAddress_value, rootsAddress_value]
        rfl
  · left
    simp only [ten, ↓reduceDIte, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end ShrincsProofs.Rust.Avx2Fors
