# 8. One specification for the Rust and the C

The Rust is proved in Lean and the C in Rocq. These two programs do not read each other's files, so BIP 363 is written once for each. If the two texts differed by one detail, both proofs would still pass, and the Rust and the C could still disagree. Two theorems close this gap.

```text
the Rust ◀─proof─▶ the BIP in Lean ◀─theorem 1─▶ the same, in a simple form
                                                          │ exported to a file, read by Rocq
the C ◀──proof──▶ the BIP in Rocq ◀─theorem 2─▶ the text that came from Lean
```

## Theorems

Each link leads to the line where the theorem is stated.

| What it says | In Lean | In Rocq |
| --- | --- | --- |
| 1. The form made for the export is the specification of the Rust | `shrincs_verify`<br>[shrincsVerify_same](../ShrincsProofs/Export/Same.lean#L380) | |
| 2. What Rocq reads from that export is the specification of the C | | `shrincs_verify`<br>[the_two_specifications_agree](../c/import/SameVerify.v#L426) |

## Exactly what they say

- **Theorem 1** holds for every input. The simple form uses only numbers and lists: [Specification.lean](../ShrincsProofs/Export/Specification.lean).
- **Theorem 2** holds for every message, context and key, and every signature made of bytes. It rests on no axiom, only on a rule that Rocq's kernel applies to what comes from Lean, `definitional UIP`: two proofs of one equality are the same, as they are in Lean.
- **The file between the two** is [specification.txt](../c/import/specification.txt). The checker exports it from Lean again and refuses a difference, then gives it to Rocq.
- **Both texts also run.** On the 176 test vectors of the library, they answer as the reference implementation of the BIP does.

What carries the text from Lean to Rocq is believed, not proved: point 3 of [ASSUMPTIONS.md](../ASSUMPTIONS.md#assumptions) names it.

---

[← The whole verification](7-whole-verification.md) · [All the blocks](../README.md#what-is-proved) · [The SHA instructions of x86-64 →](9-x86-64-instructions.md)
