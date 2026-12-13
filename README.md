# BCK non-redundancy

Two research manuscripts developed with GPT-6.3 Astra. Both were independently reviewed within the project, but neither has been externally peer reviewed.

A BCK constraint on three ordered variables accepts all permutations of `0,1,2` except `012`. A family is non-redundant when every constraint has an assignment that violates it and no other constraint. For n variables these manuscripts give:

- A lower bound of `(1/3 − o(1)) n log(n) / log(log(n))` ([construction](bck-is-not-linear.md)).
- An upper bound of `n^(1+o(1))`, even for ordered chains that rule out at least one surviving assignment at each step ([upper bound](the-exponent-of-bck-nonredundancy.md), [technical appendix](independent-triangle-areas.md)).

Together they give negative answers to both tightness questions for the three-color predicate in [§6 of Brakensiek et al.](https://arxiv.org/pdf/2610.38664v1#page=22): neither the previous `O(n^(4/3))` upper bound nor an `O(n)` upper bound gives the correct order. The sharp order is open.

## Reproduce the finite certificate

Run `python3 verify_tables.py` with Python 3 (no dependencies). This checks the small color tables used by the lower-bound construction, not the complete asymptotic proofs.

### Lean 4

The [Lean certificate](C6.lean) was checked with Lean **4.26.0** (only the bundled `Std` library is needed). With Elan installed, run:

```sh
lean C6.lean
```

It proves the 48 primary and 288 secondary color checks, including wrap-around edges, and verifies the lookup table. The finite proofs use kernel reduction via `decide`, not `native_decide`; the displayed axiom report contains only standard Lean axioms (`propext`, and `Quot.sound` for table coverage and distinctness). The Lean file does **not** yet formalize the entire asymptotic lower bound or the upper bound.
