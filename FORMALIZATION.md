# Formalization status

Toolchain: **Lean 4.26.0**, listed in [lean-toolchain](lean-toolchain). Run `bash verify_lean.sh` from a checkout with Lean (or Elan) installed. The script builds in a fresh temporary directory, prints the axiom dependencies declared by the sources, and leaves the checkout unchanged.

| File | What the kernel checks |
| --- | --- |
| [C6.lean](C6.lean) | The 48 primary and 288 secondary finite color checks, including wrap-around and table coverage |
| [Slices.lean](Slices.lean) | Private witness construction for each tuple in any finite product built from a bipartite graph with no four-cycle |
| [Affine.lean](Affine.lean) | An algebraic incidence model and its no-four-cycle property under the stated algebraic hypotheses |
| [Finite.lean](Finite.lean) | Counting and conversion to the nine-bit Boolean encoding |
| [Unbounded.lean](Unbounded.lean) | An explicit integer point–line model and the unconditional theorems `BCK.not_linear`, `BCK.bool_not_linear` |

The five original files were built together in a fresh Linux directory with the official Lean release. The two unconditional headline theorems use only `propext` and `Quot.sound`; the separately stated algebraic incidence theorem also uses standard `Classical.choice`. The scripts use no `sorry` or `native_decide`. [LogBound.lean](LogBound.lean) proves a size-by-size bound in the same variable budget: if `L = floor(log₂ n) ≥ 4096` and `u = floor(log₂ L)`, there are three-color and nine-bit instances with `3t` and `t` constraints respectively and `9(u+5)t ≥ nL`. Converting the integer logarithms to natural logarithms gives the manuscript's asymptotic lower constants `1/3` and `1/9`; this last real-log limit is stated on paper. Neither asymptotic upper bound is formalized.

## Punctured identity: two parabolas

Run `bash formalization/p1/verify.sh` using the same pinned toolchain.

- [Parabolas.lean](formalization/p1/Parabolas.lean) proves the corner and opposite-pair geometric facts for the odd-characteristic construction.
- [Witnesses.lean](formalization/p1/Witnesses.lean) proves that a single assignment makes the prescribed clause the unique forbidden pattern.
- [Counts.lean](formalization/p1/Counts.lean) proves the finite lower bound with `4q^4+4q^3` variables and `q^5` constraints for any supplied finite field of order `q` with `2 ≠ 0` and explicit finite numbering. It also includes unconditional instances for `q=3` and `q=5`, and the switching construction.

- [Primes.lean](formalization/p1/Primes.lean) gives unconditional instances for every odd prime and rules out any eventual bound with exponent strictly below 5/4 (9/4 for the switched predicate). These primes are shown to exist arbitrarily far out.

- [Interval.lean](formalization/p1/Interval.lean) proves the elementary prime interval needed for padding; [AllLarge.lean](formalization/p1/AllLarge.lean) proves the unconditional lower bounds of orders 5/4 and 9/4 for **every** size `n ≥ 167,772,160`, with explicit non-sharp constants.

### Complete-link subclass

- [CompleteUpper.lean](formalization/p1/CompleteUpper.lean) proves the integer inequality `4(4t − n)₊⁴ ≤ n⁵`, and the sharper form using the actual number of edge variables, under the paper's complete-links, edge-naming and private-witness hypotheses.
- [CompleteExamples.lean](formalization/p1/CompleteExamples.lean) verifies that the two-parabola constructions satisfy those hypotheses, and that the leading constant is approached along arbitrarily large examples. It also gives the matching upper ratio in integer inequalities.

This does not prove a general upper bound for the punctured predicate, nor an all-size sharp leading constant.

### General switch reduction

[SwitchTransfer.lean](formalization/p1/SwitchTransfer.lean) does not assume complete links or distinct variable positions. From any `t`-clause switched instance on `n` variables, it extracts a relative punctured instance on the same budget with `k` clauses and `t ≤ n·k + n(n+1)/2`. This is a finite transfer of any general relative upper bound, not a numerical upper bound for the relative punctured problem itself.
