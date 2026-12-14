# 数学研究选集 · Selected Mathematical Research

[完整研究归档](https://github.com/a1gaoshanlaiyige/math-research-notes) · [检索页与两仓快照](https://github.com/a1gaoshanlaiyige/math-research-notes/releases/tag/archive-2026-12-15) · [八篇中文导读](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/README.md) · [全部分科目录](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/CATALOG.md) · [选集目录](CATALOG.md) · [选集 Lean 范围](FORMALIZATION.md)

这里保留早期 BCK 证明、代表作与复算材料的原始链接。完整归档收录后续版本。跨仓阅读时请核对定理、假设和版本，尤其是 BCK 的规模范围与 Ingleton 的不同构造。

*These AI-assisted manuscripts have not been externally peer reviewed. No priority claim is made. This selection preserves earlier links and proofs. [The full archive](https://github.com/a1gaoshanlaiyige/math-research-notes) includes later manuscripts, [Lean checks and computational appendices](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/REPRODUCE.md).*

## 从原稿到后续结果

| 阅读起点 | 后续工作与核验边界 |
| --- | --- |
| [Ingleton 不等式的有限群反例](groups/ingleton/) | [长稿](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/information-theory/finite-p-groups-violating-the-ingleton-inequality.md)与[四份 Lean 源码的核验范围](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/information.md)。$3^{84}$ 阶、54 类的循环见证已重编。最小类为 4 的候选证明另需纸面论证。 |
| [BCK 与单格擦除](FORMALIZATION.md) | [任意规模的精确判定](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/bck-erasure-lean/all/README.md)补齐旧代码未覆盖的中间范围。四种预定模式和普通私有见证的结论见[主定理](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/bck-erasure-lean/all/PrivateAll.lean#L68)。 |
| [105 与 210 阶的首次分解失败](cyclotomic/first-holes-105-and-210.md) | [105 阶、次数 13 的 Lean 见证](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/cyclotomic/formalization/degree-13-105/lean/README.md)与[次数 12 的两个见证](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/cyclotomic/two-degree-twelve-witnesses.md)分列。最小性来自计算辅助证明。 |
| [Pratt 树的早期上界](number-theory/two-thirds-for-the-height-of-a-pratt-tree.md) | [熵损失稿定理 3](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/number-theory/entropy-loss-on-pratt-links.md)提出几乎处处的 $o(T\log T)$ 上界，$T=\log\log X$。尚未确定正常阶。 |
| [Erdős 470(ii) 的原始怪数稿](number-theory/primitive-weird-numbers-in-every-large-dyadic-layer.md) | [后续计数](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/number-theory/the-square-tail-among-primitive-weird-numbers.md)允许两种奇素因子重复出现。奇数怪数的存在性是另一个问题。 |
| [Linial–Meshulam 单连通阈值](combinatorics/simple-connectivity-threshold.md) | [候选证明的讨论](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/discrete.md)区分常数两侧与临界等号。 |
| [圆分多面体的正规性](cyclotomic/normality.md) | [按阶数和格点模型阅读](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/number.md)，区分一般分类、显式见证和最小次数。 |
| [混特征 pro-2 恒等式](groups/pro-2-identity.md) | [群论与同余塔](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/groups.md)。原文给出的是完备化中的非平凡元素。 |

## 归档中的其他方向

- [零一行列式与正解的精确分母](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/combinatorics/prescribing-a-binary-determinant-and-the-exact-denominator-of-a-positive-solution.md) · [四方稳定子态](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/arithmetic-tensors/four-register-stabilizers.md) · [三种信道对数项](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/information-theory/three-logarithmic-terms-in-the-normal-approximation-for-channel-coding.md)
- [六次碰撞与三座障碍物](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/dynamical-systems/a-six-bounce-response-determines-three-analytic-scatterers.md) · [亏格五的 K₀ 例子](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/k-theory/genus-five-absolute-k0-minimum.md) · [三维 Gersten 复形](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/gersten/transverse-effacement.md)
- [PA 与有限步 Goodstein 计算](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/logic/pa-goodstein/README.md) · [算术 Tate 类和 Lefschetz 对应](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/geometry.md) · [开放问题的特例和计算](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/guide/explorations.md)

## Earlier manuscripts in this repository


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
