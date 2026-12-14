# Formalization status

**Current all-size result.** The [later archive](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/bck-erasure-lean/all/README.md) contains the [ordinary private-witness theorem for every size and prescribed mode sequence](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/bck-erasure-lean/all/PrivateAll.lean#L68). Its clean build checks 230 source files and 328 axiom reports. The files and ranges below document the earlier snapshot in this repository.

Toolchain: **Lean 4.26.0**, listed in [lean-toolchain](lean-toolchain). Run `bash verify_lean.sh` from a checkout with Lean (or Elan) installed. The script builds in a fresh temporary directory, prints the axiom dependencies declared by the sources, and leaves the checkout unchanged.

| File | What the kernel checks |
| --- | --- |
| [C6.lean](C6.lean) | The 48 primary and 288 secondary finite color checks, including wrap-around and table coverage |
| [Slices.lean](Slices.lean) | Private witness construction for each tuple in any finite product built from a bipartite graph with no four-cycle |
| [Affine.lean](Affine.lean) | An algebraic incidence model and its no-four-cycle property under the stated algebraic hypotheses |
| [Finite.lean](Finite.lean) | Counting and conversion to the nine-bit Boolean encoding |
| [Unbounded.lean](Unbounded.lean) | An explicit integer point–line model and the unconditional theorems `BCK.not_linear`, `BCK.bool_not_linear` |

The five original files were built together in a fresh Linux directory with the official Lean release. The two unconditional headline theorems use only `propext` and `Quot.sound`; the separately stated algebraic incidence theorem also uses standard `Classical.choice`. The scripts use no `sorry` or `native_decide`. [LogBound.lean](LogBound.lean) proves a size-by-size bound in the same variable budget: if `L = floor(log₂ n) ≥ 4096` and `u = floor(log₂ L)`, there are three-color and nine-bit instances with `3t` and `t` constraints respectively and `9(u+5)t ≥ nL`. Converting the integer logarithms to natural logarithms gives the manuscript's asymptotic lower constants `1/3` and `1/9`; this last real-log limit is stated on paper. The sharper paper-level asymptotic upper bounds are not formalized here; see below for the kernel-checked 4/3 upper bound.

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

The complete-link bound is not a general upper bound and does not give an all-size sharp leading constant.

### General relative upper bound

[GeneralUpper.lean](formalization/p1/GeneralUpper.lean) proves `t³ ≤ 2048 · 81^(n.log2.log2+1) · n⁴` for any `Relative n t`, and the simpler `t³ ≤ 2^18 · (n.log2+1)^7 · n⁴`. Here `log2` is the integer floor, with `log2 0 = 0`. This is an exponent of 4/3 up to polylogarithmic factors. It allows repeated variables and does not assume complete links. It applies to relative non-redundancy of P₁ under the Q₁ promise, not ordinary P₁ without the promise; it does not formalize an ordered-witness or 70/53 bound.

The auxiliary files [MatrixTrace.lean](formalization/p1/MatrixTrace.lean), [LocalPairs.lean](formalization/p1/LocalPairs.lean) and [LevelGrowth.lean](formalization/p1/LevelGrowth.lean) verify squared witness elimination, pair packing, and iterated growth.

### General switch reduction

[SwitchTransfer.lean](formalization/p1/SwitchTransfer.lean) does not assume complete links or distinct variable positions. From any `t`-clause switched instance on `n` variables, it extracts a relative punctured instance on the same budget with `k` clauses and `t ≤ n·k + n(n+1)/2`. This transfers any general relative upper bound to the switched problem.

[SwitchUpper.lean](formalization/p1/SwitchUpper.lean) combines the transfer with the general relative upper bound to prove `t³ ≤ 2^21 · (n.log2+1)^7 · n⁷` for any `Switched n t`. Together with the switched constructions this gives 9/4 lower and 7/3 upper exponents up to logarithms on the upper side. The payload and switch use the same variable budget, with repetitions allowed.

### Ordered witnesses

[OrderedUpper.lean](formalization/p1/OrderedUpper.lean) proves the same general relative upper bound for sequences: each clause needs an assignment that realizes its own forbidden target and satisfies all strictly earlier clauses, with **no requirement on later clauses**. [OrderedSwitch.lean](formalization/p1/OrderedSwitch.lean) proves the corresponding ordered switch transfer and the same 7/3 upper exponent up to logarithms. The proofs do not establish a weighted sparsification theorem or the 70/53 and 123/53 exponents.

### Removing the logarithmic loss

[MixedUpper.lean](formalization/p1/MixedUpper.lean) proves `t³ ≤ 55³ · n⁴` for ordered and ordinary relative P₁, with no polylogarithmic loss or complete-link assumption. In the ordered proof each clause can have its own forbidden permutation of the six permitted Q₁ words. [MixedSwitch.lean](formalization/p1/MixedSwitch.lean) proves `t³ ≤ 56³ · n⁷` for the ordinary and ordered switched variants. Both bounds allow repeated variables. [PunctureTwo.lean](formalization/p1/PunctureTwo.lean) checks the corresponding statements for P₂ and its switch. These are explicit upper bounds, not matching the 5/4 and 9/4 lower exponents, nor bounds for the base predicate without its promise.

### Nine-bit and three-color BCK upper bounds

[AllNine.lean](formalization/p1/AllNine.lean) removes the outer promise for the full nine-bit predicate: the current witness can fail even by a non-permutation. It gives `t³ ≤ 56³ · n⁴` for both ordinary and ordered non-redundancy in a common budget of n bits. [BCKBridge.lean](formalization/p1/BCKBridge.lean) matches this predicate with the original root-level `BCK.NRBits` and proves `BCK.NR.upper` with `t³ ≤ 56³ · (3n)⁴` through a three-bit one-hot encoding for each color variable. This is an upper bound valid for every finite size; it does not formalize a smaller asymptotic exponent from a separate manuscript.

### Ordinary eight-bit erasure: sharp leading coefficient

[SharpErasure.lean](formalization/p1/SharpErasure.lean) proves the upper bound `8t ≤ n² + 8n floor(log₂ n) + 15n` even for earlier-only witnesses and arbitrary choices of P₁/Q₁/P₂/Q₂ made separately at each clause. A lower construction works with ordinary private witnesses for every `n` and every corresponding list of modes: it has `k(k−1)/2` clauses, where `k = floor(max(n−1,0)/2)`, and satisfies `n² ≤ 8t+6n`. Thus the sharp leading term of the ordinary (and of the ordered) maximum is `n²/8`. This is not an exact maximum at finite n. These results allow repeated variables, impose no restriction on the word that rejects the current clause, and add no switch. They are distinct from the smaller 4/3 upper exponent for the relative promise model above. The same file checks the word-by-word projection from 3×3 permutation patterns and the two erasure positions.

[LinearErasure.lean](formalization/p1/LinearErasure.lean) sharpens the upper estimate to `8t ≤ n² + 16n` for the same ordinary and ordered scope. Together with the construction above, the maximum is now bounded on both sides to within a linear error of `n²/8`. The proof charges a loss only to a merge that decreases the number of blocks, not to the sizes of merged blocks.

### Exact maximum for ordered ordinary eight-bit erasures

[ExactChain.lean](formalization/p1/ExactChain.lean) proves a finite if-and-only-if: for every prescribed sequence of the four P₁/Q₁/P₂/Q₂ modes, an ordered chain of length t in n shared Boolean variables exists precisely when t is at most n for n < 3, and at most `n+1+k(k−1)/2` otherwise, where `k=floor((n−1)/2)`. There are no prerequisites on the order of modes or distinctness of labels. A witness must pass all earlier clauses and fail its own, without conditions on later clauses. This gives an exact maximum for ordered chains only: the ordinary private-witness results below concern a different requirement. The independent [small-instance checker](formalization/p1/check-exact-chain.js) enumerates the slot words and feasible mode sequences for `0 ≤ n ≤ 5`.

## Exact ordinary private families for large variable budgets

In [`PrivateExact.lean`](formalization/p1/PrivateExact.lean#L48),
`Erasure.Star.exact_all` allows all four modes, each prescribed separately,
with repetitions of variable labels. Each witness rejects its own test
and accepts **every** other test. For `n ≥ 5669`, put
`k = (n-1)/2` (integer division) and `h = (n-1)%2`. The attainable lengths
are those at most `binom(k,2)+h`, plus one further length if at most
`h+1` tests are in mode P1. The upper bound includes the derivation of
the star structure from a near-maximal family; no star is assumed.
This is the ordinary, not relative, problem. The cutoff is a sufficient
bound, not asserted optimal.

The improved [`PrivateThreshold.lean`](formalization/p1/PrivateThreshold.lean#L101)
extends the same classification to **`n ≥ 251`**. This uses the smaller
bound on non-star witnesses, not an assumption that the large star is
already present. Separately, [`PrivateSmall.lean`](formalization/p1/PrivateSmall.lean#L115)
proves that `t ≤ n` is necessary and sufficient for `n ≤ 6`, even with
arbitrary prescribed mixtures of the four modes. The lower bound
`t ≤ n` works at all sizes
([`PrivatePath.lean`](formalization/p1/PrivatePath.lean#L54)).
[PrivateThermal.lean](formalization/p1/PrivateThermal.lean#L94) extends the same
ordinary private-witness classification to **`n ≥ 81`**. For small sizes,
[PrivateEight.lean](formalization/p1/PrivateEight.lean) extends the exact
`t ≤ n` result to **`n ≤ 8`**. The two earlier files leave `9 ≤ n ≤ 80` open. Neither result assumes the relative promise.

The [complete proof](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/bck-erasure-lean/all/README.md) now includes these sizes. For `n ≤ 12`, the criterion is `t ≤ n`. For `n ≥ 13`, write `n = 2k + 1 + h` with `h ∈ {0,1}` and set `B = k(k−1)/2 + h`. Every sequence of length at most `B` works. At length `B+1` the count of P₁ must be at most `h+1`, and longer sequences are impossible.
