# Math Research Notes

独立数学研究、可复现证书与 Lean 源码。这个公开仓最初从 BCK 开始，现在也收录数论、拓扑、圆分算术、K 理论和算术 Tate 类研究。旧 BCK 链接保留。

Public research manuscripts and verification artifacts, developed with GPT-6.3 Astra assistance. The manuscripts received internal independent checks; they are not externally peer reviewed and make no priority claim. Conditional claims are labeled. [Full manuscript catalog](CATALOG.md) · [Lean status and reproduction](FORMALIZATION.md)

## Start here

| Area | Entry point |
| --- | --- |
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
