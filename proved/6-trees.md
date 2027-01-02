# 6. Trees

A public key is 48 bytes and stands for many one-time keys. These keys are the leaves of a tree, and the public key holds its root. A signature gives one leaf and its neighbour at each level. The verifier hashes them two by two, up to the root.

```text
              root                     in the public key
             /    \
          node    neighbour 2          in the signature
         /    \
      leaf    neighbour 1              in the signature
```

The climb proves that the leaf belongs to the key. If it took left for right, or skipped a level, a good signature would be refused. If it stopped too early, a leaf that is not in the tree could pass.

SHRINCS has three kinds of trees. **FXMSS** holds the keys of the signatures with state: its leaves can be at different heights, so that the first signatures of a key are the shortest. **FORS** is ten small trees of thirteen levels: the digest chooses one leaf in each, and the ten roots make one key. **XMSS** is a tree of nine levels. Five of them, one above the other, make the **hypertree**: each signs the root of the one below.

## Theorems

Each link leads to the line where the theorem is stated.

| What it computes | Rust | C |
| --- | --- | --- |
| The root of FXMSS, from a leaf and its path | `trees::fxmss_root_from_leaf`<br>[fxmss_root_from_leaf_spec](../ShrincsProofs/Rust/Fxmss.lean#L49) | `shrincs_fxmss_root_from_leaf`<br>[body_fxmss_root_from_leaf](../c/proofs/VerifTrees.v#L75) |
| The FORS key, from the ten leaves and their paths | `trees::fors_public_key_from_signature`<br>[fors_public_key_from_signature_spec](../ShrincsProofs/Rust/Fors.lean#L459) | `shrincs_fors_public_key_in_tree`<br>[body_fors_public_key_in_tree](../c/proofs/VerifFors.v#L380) |
| The root of one XMSS tree, from a leaf and its path | `trees::xmss_root_from_leaf`<br>[xmss_root_from_leaf_spec](../ShrincsProofs/Rust/Xmss.lean#L99) | `shrincs_xmss_root_in_tree`<br>[body_xmss_root_in_tree](../c/proofs/VerifXmss.v#L92) |
| The root of the hypertree, after its five layers | `verify::hypertree_root`<br>[hypertree_root_spec](../ShrincsProofs/Rust/Hypertree.lean#L144) | `shrincs_hypertree_root`<br>[body_hypertree_root](../c/proofs/VerifHypertree.v#L120) |

## Exactly what they say

- **FXMSS.** The climb gives the root of `fxmss_pubkey_from_sig` of the BIP, for every path that ends at the root or below.
- **FORS.** The code climbs the ten trees together, one level at a time. The BIP climbs them one after the other. The theorem says that the key is the same (`fors_pubkey_from_sig`).
- **XMSS.** The climb of nine levels gives the root of `xmss_pubkey_from_sig`.
- **The hypertree.** The five layers give the root that `hypertree_verify` compares with the public key.
- **In C**, the theorems are about public values. The erasure of secret ones, which signing needs, is outside them.

---

[← One-time signatures](5-one-time-signatures.md) · [All the blocks](../README.md#what-is-proved) · [The whole verification →](7-whole-verification.md)
