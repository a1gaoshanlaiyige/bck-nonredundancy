# Formalization status

Toolchain: **Lean 4.26.0**, listed in [lean-toolchain](lean-toolchain). Run `bash verify_lean.sh` from a checkout with Lean (or Elan) installed. The script builds in a fresh temporary directory, prints the axiom dependencies declared by the sources, and leaves the checkout unchanged.

| File | What the kernel checks |
| --- | --- |
| [C6.lean](C6.lean) | The 48 primary and 288 secondary finite color checks, including wrap-around and table coverage |
| [Slices.lean](Slices.lean) | Private witness construction for each tuple in any finite product built from a bipartite graph with no four-cycle |
| [Affine.lean](Affine.lean) | An algebraic incidence model and its no-four-cycle property under the stated algebraic hypotheses |
| [Finite.lean](Finite.lean) | Counting and conversion to the nine-bit Boolean encoding |
| [Unbounded.lean](Unbounded.lean) | An explicit integer point–line model and the unconditional theorems `BCK.not_linear`, `BCK.bool_not_linear` |

The five files were built together in a fresh Linux directory with the official Lean release. The two unconditional headline theorems use only `propext` and `Quot.sound`; the separately stated algebraic incidence theorem also uses standard `Classical.choice`. The scripts use no `sorry` or `native_decide`. The exact leading constant in the lower bound and both upper bounds remain on-paper proofs. This table does not certify other manuscripts.
