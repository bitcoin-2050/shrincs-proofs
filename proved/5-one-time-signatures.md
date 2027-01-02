# 5. One-time signatures

A one-time key is a row of hash chains: 32 chains with state (WOTS+C), 35 without (WOTS-TW). Each chain starts at a secret, and each step hashes the value before it. The last value of each chain is public.

```text
step      0 ──hash──▶ 1 ──hash──▶ … ──▶ 9 ──hash──▶ … ──hash──▶ 15
        secret                   in the signature             public
                                 └─── the verifier walks this ───┘
```

The [message digest](4-message-digest.md) says where each chain stops, from 0 to 15. The signature holds the value at that step. The verifier walks the rest of the chain, and the ends of all the chains give back the one-time public key.

Anyone can walk a chain forward. So a forger would like to move a stop up, and sign another message with the values of the first. Two rules forbid it. WOTS-TW adds a checksum: when one stop goes up, another must go down. WOTS+C wants the 32 stops to add up to 240, always. A mistake in either rule would turn one signature into many.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| A hash cut into small numbers: the stops of the chains, the leaves to open | `indexes::base_2b`<br>[base_2b_spec](../ShrincsProofs/Rust/Base2b.lean#L198) | `shrincs_base_2b`<br>[body_base_2b](../c/proofs/VerifBase2b.v#L91) |
| The 35 stops of WOTS-TW, checksum included | `indexes::wots_tw_message_to_indexes`<br>[wots_tw_message_to_indexes_spec](../ShrincsProofs/Rust/Checksums.lean#L305) | `shrincs_wots_tw_message_to_indexes`<br>[body_wots_tw_message_to_indexes](../c/proofs/VerifChecksums.v#L185) |
| The 32 stops of WOTS+C, or a refusal if they do not add up to 240 | `indexes::wots_c_constant_sum_indexes`<br>[wots_c_constant_sum_indexes_spec](../ShrincsProofs/Rust/Checksums.lean#L194) | `shrincs_wots_c_constant_sum_indexes`<br>[body_wots_c_constant_sum_indexes](../c/proofs/VerifChecksums.v#L68) |
| Every chain walked to its end | `chains::walk_public_chains`<br>[walk_public_chains_spec](../ShrincsProofs/Rust/Chains.lean#L925) | `shrincs_walk_chains`<br>[body_walk_chains](../c/proofs/VerifChainWalk.v#L365) |
| The public key that a WOTS+C signature leads to | `wots::wots_c_public_key_from_signature`<br>[wots_c_public_key_from_signature_spec](../ShrincsProofs/Rust/WotsC.lean#L117) | `shrincs_wots_c_public_key_from_signature`<br>[body_wots_c_public_key_from_signature](../c/proofs/VerifWotsC.v#L79) |
| The public key that a WOTS-TW signature leads to | `wots::wots_tw_public_key_from_signature`<br>[wots_tw_public_key_from_signature_spec](../ShrincsProofs/Rust/WotsTw.lean#L41) | `shrincs_wots_tw_public_key_in_tree`<br>[body_wots_tw_public_key_in_tree](../c/proofs/VerifWotsTw.v#L150) |

## Exactly what they say

- **`base_2b`.** For every input, every width from 1 to 16 bits and every output length that fits in memory, the function returns exactly the numbers of the specification. In Rust it never panics, overflows or reads out of bounds. In C every shift is one that the language defines, and the function reads and writes only its two arrays.
- **The stops.** For every 16 bytes, the stops and the checksum are those of BIP 363, or the refusal is.
- **The walk.** The code walks the chains side by side, to go faster. Each one still ends at the value that the BIP reaches by walking it alone (`wots_c_chain_iter`).
- **The keys.** They are those of `wots_c_pubkey_from_sig` and `wots_tw_pubkey_from_sig` of the BIP. A WOTS+C signature whose counter does not give the sum of 240 has no key.
- **In C**, the same functions also serve to sign, and then erase their secrets. These theorems are about public values: a verification has no secret.

---

[← The message digest](4-message-digest.md) · [All the blocks](../README.md#what-is-proved) · [Trees →](6-trees.md)
