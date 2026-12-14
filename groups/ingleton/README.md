# Ingleton violations in finite p-groups

[Three-page proof (PDF)](Ingleton-p-groups.pdf) · [Python check](check_ingleton.py) · [Craven’s paper, §5](https://doi.org/10.1007/s00013-026-02308-0)

**Research draft · 15 December 2026.** AI assisted in reconstructing the proof from a description of the construction, writing the note and checking examples. The argument has not been externally peer reviewed or formally verified. We make no claim of priority or minimal order.

**中文摘要**　这份 AI 辅助重建的三页手稿给出一族有限 $p$-群，提出对 Craven 文末四问的回答。取 $p=3$ 就得到奇数阶幂零群的候选反例。欢迎核查交集计算和双计数证明。尚未外审或形式化，不主张首创或最小阶。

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

The script checks seven finite cases by local matrix multiplication or by solving linear systems over the prime field. The general argument, the nilpotency class calculation and the counting lemma require the written proof.
