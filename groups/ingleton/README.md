# Ingleton violations in finite p-groups

[Three-page proof (PDF)](Ingleton-p-groups.pdf) · [Python check](check_ingleton.py) · [Craven’s paper, §5](https://doi.org/10.1007/s00013-026-02308-0)

**Research draft · 15 December 2026.** AI assisted in reconstructing the proof from a description of the construction, writing the note and checking examples. This original short note has not been externally peer reviewed. Only the parts listed below have subsequent formal checks. We make no claim of priority or minimal order.

**中文摘要**　这份 AI 辅助重建的三页手稿给出一族有限 $p$-群，讨论 [Craven 正式刊本第 5 节末的四个问题](https://link.springer.com/article/10.1007/s00013-026-02308-0)。取 $p=3$ 就得到奇数阶幂零群的候选反例。欢迎核查交集计算和双计数证明。短稿尚未外审，后续部分形式化见下，不主张首创或最小阶。

## Later proofs and checks

[Long manuscript](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/information-theory/finite-p-groups-violating-the-ingleton-inequality.md) · [Verification record](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/REPRODUCE.md) · [幂零类门槛稿](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/information-theory/the-exact-nilpotency-class-threshold-for-the-ingleton-inequality.md)

The [Lean witness](https://github.com/a1gaoshanlaiyige/math-research-notes/blob/main/information-theory/lean/ingleton-family/IngletonClass.lean#L506) checks an odd-order group of order $3^{84}$ and class 54, the odd sizes of all six pair intersections and the violation on the same group. Further declarations cover the cyclic family and the product criterion. They do not cover the compressed construction or the proposed lower bound ruling out all groups of class at most three.

下方脚本与长稿的第三、第四个子群编号互换。比较交集表时将 13 与 14、23 与 24、123 与 124 分别对调，最终比值相同。[早期预印本](https://arxiv.org/pdf/2505.22565#page=13)的末尾还有关于第三个子群能否为循环群的问题。正式刊本已给出循环子群例子。

## How to check the proposed counterexample

For each prime $p$, use a cyclic shift on $p^3$ copies of the upper unitriangular group $\mathrm{UT}_3(\mathbb F_p)$. The proposed Ingleton ratio is $R=p$, whereas the inequality requires $R\leq 1$.

1. **Page 1.** Fix a shift $t$. For $t\ne 0$, membership in both $H_3$ and $H_4$ would force the same matrix coordinate to equal two distinct basis vectors. This makes $H_3\cap H_4$ trivial. The table gives all the other factors.
2. **Page 2.** Switch to translations by $\mathbb F_p^3$ and keep just the zeroth and first moments of the last coordinate. Check that the two basis vectors still have distinct images.
3. **Page 3.** A separate counting argument shows that if $H_{13}H_{14}=H_{14}H_{13}$ as sets, then $R\leq 1$. This would exclude an abelian $H_1$ and, by symmetry, an abelian $H_2$.

## Reproduce the finite cases

Run the following from the repository root with Python 3.8 or later. No third-party packages are needed.

```sh
python3 groups/ingleton/check_ingleton.py
```

| Construction at $p=3$ | Group order | Numerator | Denominator | $R$ |
| --- | ---: | ---: | ---: | ---: |
| Cyclic shifts, 27 positions | $3^{84}$ | $3^{61}$ | $3^{60}$ | 3 |
| Compressed, 27 positions | $3^{59}$ | $3^{59}$ | $3^{58}$ | 3 |

The script checks seven finite cases by local matrix multiplication or by solving linear systems over the prime field. See the written proof for the general argument and the links above for the scope of the later Lean checks.
