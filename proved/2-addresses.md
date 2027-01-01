# 2. Addresses

One verification computes hundreds of hashes. Each has an address: 22 bytes that say which tree, which leaf, which chain and which step the hash belongs to. So two hashes at two places never have the same input. If two places shared an address, a value made for one could be used in the other, and a forger looks for exactly that.

```text
byte   0         1 to 8        9        10 to 13    14 to 17    18 to 21
     ┌─────────┬─────────────┬────────┬───────────┬───────────┬───────────┐
     │ height  │ index       │ type   │ number    │ number    │ number    │
     └─────────┴─────────────┴────────┴───────────┴───────────┴───────────┘
```

The type says what the three numbers mean.

SHRINCS signs in two ways. **With state**, the signer remembers which keys it has used, and the signature is short. **Without state**, it remembers nothing, and the signature is longer. Each way has its own types of address, so a hash of one never serves in the other. Without state, the first two fields are the layer and the tree.

## Theorems

Each link leads to the line where the theorem is stated.

| The address of | Rust | C |
| --- | --- | --- |
| **Signatures with state** | | |
| One step of a chain | `address::Address::wots_c_hash`<br>[wots_c_hash_spec](../ShrincsProofs/Rust/Addresses.lean#L121) | `shrincs_address_write_wots_c_hash`<br>[body_address_write_wots_c_hash](../c/proofs/VerifAddresses.v#L131) |
| A one-time public key | `address::Address::wots_c_public_key`<br>[wots_c_public_key_spec](../ShrincsProofs/Rust/Addresses.lean#L127) | `shrincs_address_write_wots_c_public_key`<br>[body_address_write_wots_c_public_key](../c/proofs/VerifAddresses.v#L107) |
| The search for a counter that gives the right sum | `address::Address::wots_c_grind`<br>[wots_c_grind_spec](../ShrincsProofs/Rust/Addresses.lean#L133) | `shrincs_address_write_wots_c_grind`<br>[body_address_write_wots_c_grind](../c/proofs/VerifAddresses.v#L115) |
| A node of the tree | `address::Address::fxmss_tree`<br>[fxmss_tree_spec](../ShrincsProofs/Rust/Addresses.lean#L139) | `shrincs_address_write_fxmss_tree`<br>[body_address_write_fxmss_tree](../c/proofs/VerifAddresses.v#L123) |
| **Signatures without state** | | |
| One step of a chain | `address::Address::wots_tw_hash`<br>[wots_tw_hash_spec](../ShrincsProofs/Rust/StatelessAddresses.lean#L16) | `shrincs_address_write_wots_tw_hash`<br>[body_address_write_wots_tw_hash](../c/proofs/VerifStatelessAddresses.v#L11) |
| A one-time public key | `address::Address::wots_tw_public_key`<br>[wots_tw_public_key_spec](../ShrincsProofs/Rust/StatelessAddresses.lean#L23) | `shrincs_address_write_wots_tw_public_key`<br>[body_address_write_wots_tw_public_key](../c/proofs/VerifStatelessAddresses.v#L19) |
| A node of a tree of one-time keys | `address::Address::xmss_tree`<br>[xmss_tree_spec](../ShrincsProofs/Rust/StatelessAddresses.lean#L29) | `shrincs_address_write_xmss_tree`<br>[body_address_write_xmss_tree](../c/proofs/VerifStatelessAddresses.v#L27) |
| A node of a FORS tree | `address::Address::fors_tree`<br>[fors_tree_spec](../ShrincsProofs/Rust/StatelessAddresses.lean#L35) | `shrincs_address_write_fors_tree`<br>[body_address_write_fors_tree](../c/proofs/VerifStatelessAddresses.v#L35) |
| The ten FORS roots together | `address::Address::fors_roots`<br>[fors_roots_spec](../ShrincsProofs/Rust/StatelessAddresses.lean#L42) | `shrincs_address_write_fors_roots`<br>[body_address_write_fors_roots](../c/proofs/VerifStatelessAddresses.v#L43) |
| **Both** | | |
| The same address, for another chain | `address::Address::with_chain_index`<br>[with_chain_index_spec](../ShrincsProofs/Rust/Addresses.lean#L146) | |

## Exactly what they say

- **With state.** For every height, every index and every chain, the 22 bytes are those that BIP 363 gives.
- **Without state.** The same, for every layer, every tree and every index.
- **`with_chain_index`** changes the four bytes of the chain and no other.
- **In C**, each function writes the same 22 bytes as the Rust, and nothing else.

---

[← SHA-256](1-sha256.md) · [All the blocks](../README.md#what-is-proved) · [Hashes under a key →](3-hashes.md)
