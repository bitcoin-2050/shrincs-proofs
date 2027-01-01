# 3. Hashes under a key

Every hash in the chains and the trees has the same form. It starts with the seed of the public key, then the [address](2-addresses.md), then the value to hash. So work done to break one key is of no use against another. A mistake here would change every chain and every root, and no good signature would pass.

```text
SHA-256( seed of the key │ 48 zeros │ address  │ value )  ──▶  the first 16 bytes
         16 bytes                     22 bytes
         └────── one block ────────┘
```

The first block is the same for a whole key. The code hashes it once, keeps the state, and starts every other hash from there.

BIP 363 gives a name to each use of this hash. **F** is one step of a chain. **H** makes a parent from its two children in a tree. **T** turns many values into one. **H_grind** searches for a counter, and is the only one with a shorter address.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| **The hashes** | | |
| The state after the first block, kept for the whole key | `tweakable::TweakableHash::new`<br>[new_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L452) | `shrincs_tweakable_init`<br>[body_tweakable_init](../c/proofs/VerifTweakable.v#L429) |
| H, a parent from its two children | `tweakable::TweakableHash::node_hash`<br>[node_hash_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L499) | `shrincs_node_hash`<br>[body_node_hash](../c/proofs/VerifTweakable.v#L495) |
| H_grind, the hash of a digest and a counter | `tweakable::TweakableHash::grind_hash`<br>[grind_hash_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L518) | `shrincs_grind_hash`<br>[body_grind_hash](../c/proofs/VerifTweakable.v#L522) |
| T, many values turned into one | `tweakable::TweakableHash::compress_values`<br>[compress_values_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L539) | `shrincs_compress_values`<br>[body_compress_values](../c/proofs/VerifTweakable.v#L556) |
| **F, one step of a chain** | | |
| The block to hash for one step | `tweakable::f_block`<br>[f_block_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L313) | `shrincs_f_block`<br>[body_f_block](../c/proofs/VerifTweakable.v#L198) |
| The same block, for another step | `tweakable::set_chain_step`<br>[set_chain_step_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L739) | `shrincs_set_chain_step`<br>[body_set_chain_step](../c/proofs/VerifTweakable.v#L262) |
| Several blocks hashed, each from the state of the key | `tweakable::TweakableHash::hash_blocks`<br>[hash_blocks_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L721) | `shrincs_hash_blocks`<br>[body_hash_blocks](../c/proofs/VerifTweakable.v#L483) |
| The 16 bytes that a step gives | `tweakable::chain_value`<br>[chain_value_spec](../ShrincsProofs/Rust/TweakableHashes.lean#L780) | `shrincs_chain_value`<br>[body_chain_value](../c/proofs/VerifTweakable.v#L300) |
| **Reading values of 16 bytes** | | |
| The value at a place in the bytes | `hash_values::hash_value_at`<br>[hash_value_at_spec](../ShrincsProofs/Rust/HashValues.lean#L69) | |
| The first values of the bytes | `hash_values::hash_values`<br>[hash_values_spec](../ShrincsProofs/Rust/HashValues.lean#L87) | |
| The bytes of a list of values | `hash_values::joined_values`<br>[joined_values_spec](../ShrincsProofs/Rust/HashValues.lean#L145) | |

## Exactly what they say

- **H, H_grind and T.** Under one key, the results are those of the BIP for every address and every input.
- **F.** `f_block` and `set_chain_step` write the block of one step of a chain. `hash_blocks` hashes any number of blocks, each from the state of the key. On the block of a step, that gives F of the BIP.
- **The values of 16 bytes.** The bytes read must be there: the functions that call these three prove it.
- **In C**, the output of `shrincs_node_hash` is a place of its own, apart from its two children. The theorems are about public values. The erasure of secret ones, which signing needs, is outside them.

---

[← Addresses](2-addresses.md) · [All the blocks](../README.md#what-is-proved) · [The message digest →](4-message-digest.md)
