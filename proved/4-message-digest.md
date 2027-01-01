# 4. The message digest

A signature signs a digest of the message, not the message itself. The digest binds together the message, the key and the context: a label of at most 255 bytes that says what the signature is for. If one of them was left out, a signature made for one use could pass in another.

The digest then decides what the signature must open.

```text
with state       digest + counter ──▶ 32 numbers: where each chain stops
without state    digest ──▶ 17 bytes: the leaves to open in ten FORS trees
                       ──▶ the number of a tree, and of a leaf in it
```

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| A context, or a refusal if it has more than 255 bytes | `message_digest::Context::new`<br>[context_new_spec](../ShrincsProofs/Rust/MessageDigest.lean#L22) | |
| The message bound to its context and to the key | `message_digest::BoundMessage::new`<br>[bound_new_spec](../ShrincsProofs/Rust/MessageDigest.lean#L53) | `shrincs_bound_message_init`<br>[body_bound_message_init](../c/proofs/VerifMessageDigest.v#L49) |
| **With state** | | |
| The place of the leaf, written in bytes | `message_digest::encode_leaf_position`<br>[encode_leaf_position_spec](../ShrincsProofs/Rust/MessageDigest.lean#L92) | `shrincs_encode_leaf_position`<br>[body_encode_leaf_position](../c/proofs/VerifMessageDigest.v#L13) |
| The digest | `message_digest::stateful_message_digest`<br>[stateful_message_digest_spec](../ShrincsProofs/Rust/MessageDigest.lean#L142) | `shrincs_stateful_message_digest`<br>[body_stateful_message_digest](../c/proofs/VerifMessageDigest.v#L339) |
| **Without state** | | |
| The digest | `message_digest::stateless_message_digest`<br>[stateless_message_digest_spec](../ShrincsProofs/Rust/StatelessDigest.lean#L22) | `shrincs_stateless_message_digest`<br>[body_stateless_message_digest](../c/proofs/VerifStatelessDigest.v#L30) |
| The digest cut into FORS bytes, tree and leaf | `message_digest::split_stateless_digest`<br>[split_stateless_digest_spec](../ShrincsProofs/Rust/StatelessDigest.lean#L194) | `shrincs_split_stateless_digest`<br>[body_split_stateless_digest](../c/proofs/VerifStatelessDigest.v#L163) |

## Exactly what they say

- **The binding.** A public key holds two roots, one for each kind of signature. The message is bound to its context and to the other root of the key.
- **With state**, the digest is `H_msg_sf` of the BIP.
- **Without state**, the digest is `H_msg_sl` of the BIP. It is cut as `slh_dsa_digest_message` cuts it: 17 bytes for FORS, the index of a tree and the index of a leaf.
- **In C**, the message is read where it is, and never copied.

---

[← Hashes under a key](3-hashes.md) · [All the blocks](../README.md#what-is-proved) · [One-time signatures →](5-one-time-signatures.md)
