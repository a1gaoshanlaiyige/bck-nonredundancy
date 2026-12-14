# Math Research Notes

独立数学研究、可复现证书与 Lean 源码。这个公开仓最初从 BCK 开始，现在也收录数论、拓扑、圆分算术、K 理论和算术 Tate 类研究。旧 BCK 链接保留。

Public research manuscripts and verification artifacts, developed with GPT-6.3 Astra assistance. Verification status is noted by item; manuscripts are not externally peer reviewed and make no priority claim. Conditional claims are labeled. [Full manuscript catalog](CATALOG.md) · [Lean status and reproduction](FORMALIZATION.md)

## Five representative results / 五项代表作

| Result | What the repository contains |
| --- | --- |
| [BCK non-redundancy](FORMALIZATION.md) | Bounds and checked Lean modules; for the ordinary private-witness classification after one erasure, see [the large range](formalization/p1/PrivateThermal.lean) and [the small range](formalization/p1/PrivateEight.lean). |
| [Linial–Meshulam simple-connectivity threshold](combinatorics/simple-connectivity-threshold.md) | Proposed proof of the sharp constant in Luria–Peled's Conjecture 1.3; no assertion about the probability at equality. |
| [Erdős 470(ii): infinitely many primitive weird numbers](number-theory/primitive-weird-numbers-in-every-large-dyadic-layer.md) | Proposed proof in the two-odd-prime family; not the odd-weird-number problem. |
| [Normality of cyclotomic polytopes](cyclotomic/normality.md) | A proposed classification and explicit volume-two face witnesses; see also the separate [first-hole calculation for 105 and 210](cyclotomic/first-holes-105-and-210.md). |
| [Mixed-characteristic pro-2 identity](groups/pro-2-identity.md) | Proposed proof of a nontrivial two-generator pro-2 identity for two-by-two principal congruence groups, including the characteristic-zero case with residue characteristic two; not an ordinary finite word law. |

The two newly added manuscripts are research drafts for checking, not announced solutions or Lean-verified theorems. See each manuscript for its exact scope.

## Start here

| Area | Entry point |
| --- | --- |
| Finite groups and information theory | [Ingleton violations in finite p-groups](groups/ingleton/) (AI-assisted draft, not externally reviewed) · [Python check](groups/ingleton/check_ingleton.py) |
| Constraint satisfaction | [BCK lower bound](bck-is-not-linear.md), [upper bound](the-exponent-of-bck-nonredundancy.md), [nine-bit BoolBCK](combinatorics/six-fifths-for-boolean-bck.md), [punctured identity](combinatorics/two-parabolas-for-the-punctured-identity.md) |
| Catalan predicates | [Full five-position Cat5](combinatorics/reciprocal-labels-for-the-full-catalan-five.md) |
| Topology | [Independent triangle areas and vertex counts for free abelian groups](combinatorics/independent-triangle-areas.md) |
| Number theory | [Unconditional Pratt-height bound](number-theory/two-thirds-for-the-height-of-a-pratt-tree.md), [primitive weird pairs](number-theory/primitive-weird-numbers-in-every-large-dyadic-layer.md) |
| Cyclotomic arithmetic | [First holes in orders 15r and 30r](cyclotomic/first-holes-105-and-210.md) |
| K-theory | [Newton polygons from a finite K-kernel](k-theory/newton-polygon-from-one-finite-k-kernel.md) |
| Arithmetic Tate classes | [Which extension profiles can occur?](tate/all-profiles-starting-at-one.md) |

## Reproduce BCK

```sh
python3 verify_tables.py
bash verify_lean.sh
```

The Python script checks the finite color tables. Lean checks the same tables, constructs private witnesses in arbitrary finite-dimensional products of a suitable bipartite graph, and proves that neither the three-color BCK predicate nor nine-bit BoolBCK admits a constant linear bound. It does not certify the manuscript's precise asymptotic lower bound or its upper bounds.

For the punctured-identity construction, run `python3 combinatorics/verify_parabolas.py 3 5` for the two finite enumerations, or `bash formalization/p1/verify.sh` for the Lean proof of the finite-field construction and its count. See [the precise formalization scope](FORMALIZATION.md#punctured-identity-two-parabolas).
