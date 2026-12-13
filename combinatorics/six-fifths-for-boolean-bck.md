# Six fifths for Boolean BCK

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　继续压低九位 BoolBCK 的指数。这次双圈相交只需付 $`N^{3/2}`$ 乘对数：两完整行时，按第一条边的一个原始比特、而非整行给路径分组；异行异列的两孔时，两枚角标签的差等于另两枚角标签的差。若对应的差图已连成大块，只付一个根；若未成大块，就按该差的匹配数分流。结果为九位谓词、有序链以及带权版本的 $`6/5+o(1)`$ 上界。注意这不是去掉一位后的问题，也没有给本题匹配的下界。

## 1. Result

Let R be any subset of the permutation matrices of order three, as a predicate on nine bits. Clauses use ordered tuples of n variables with repetition allowed. Write $`L(R,n)`$ for the greatest length of a list where each clause has a witness satisfying all earlier clauses and falsifying that one. Write NRD for the version requiring every witness to satisfy all other clauses.

**Theorem 1.** We have

```math
             \operatorname{NRD}(R,n)\le L(R,n)\le n^{6/5+o(1)}.
             \tag{1}
```

For arbitrary nonnegative weights a reweighted sublist of size at most $`\varepsilon^{-2}n^{6/5+o(1)}`$ suffices to preserve all assignment costs within relative error $`\varepsilon\in(0,1)`$, where cost means total weight of violations.

For the case omitting just the identity, called BoolBCK, [Brakensiek et al., Theorem 1.2](https://arxiv.org/pdf/2610.38664v1#page=3) give the ordinary non-redundancy bound $`O(n^{3/2}\log^{5/2} n)`$. We use the projection principle of [Intersecting cycles](intersecting-cycles-in-boolean-bck.md), denoted by [C], in the ordered form proved in [The lifetimes of Boolean BCK flows](the-lifetimes-of-boolean-bck-flows.md), denoted by [L]. There the exponent in (1) was $`16/13`$. The denominator five here has no dependence on which permutations are omitted, and no matching lower bound for BoolBCK is claimed.

As in [L, §1] there are at most $`n+1`$ steps failing a row or column equation at their own witness, by affine triangular evaluation. Split the rest into at most six lists by the common forbidden permutation $`\pi`$ attained, separating labels by position, now with at most $`9n`$ labels. Witness i gives permutations through clause i inclusive, with $`\pi`$ only at i in that prefix. The property is hereditary for ordered sublists. The weighted conclusion follows as in [L, §1] by applying [Brakensiek and Guruswami, Theorem 1.3](https://arxiv.org/pdf/2411.03451#page=7) to the binary code of violation patterns, with at most $`n^9`$ coordinates after identical clauses are merged.

Here is the improved input.

**Lemma 2.** On a list with the prefix property just specified suppose there are at most N labels among seven given positions, or just among two full rows or two full columns. No bound is needed on the other positions. The length is

```math
                          O(N^{3/2}\log^5(2N)).                     \tag{2}
```

We recall the conventions from [L, §2]. A bit column is a label's vector of values across witnesses. At time i we can use any function agreeing with that column on the suffix from i. Any formula for the target indicator on clause i need only hold on this suffix. If the formulas for w clauses come from a common space of functions on **all** witnesses, its dimension is at least w by triangular evaluation. On permutation inputs a product of entries in any two different rows and different columns, with suitable sign and affine terms, detects $`\pi`$; this follows by annihilating the sign character as in [C, (2)]. In Lemma 2 all affine terms can use only the retained positions by row and column sums.

## 2. Two tools for counting

Put $`L_0=\log(2N)`$. Suppose at each of certain times a requested column difference is represented, on that suffix, by a matching of size at least D on two disjoint sets of at most N labels each. That is, each matched pair gives the same prescribed difference, from bit columns with a fixed choice of signs on the two sides. Then all requests have suffix representatives in a space of dimension $`O(NL_0/D)`$, for $`1\le D\le N`$. Process them in time order, adding a pivot only when the requested function does not agree with the current span on its suffix. Each such pivot inserts its matching in a graph on the raw labels. Each inserted edge connects two different old components, otherwise a path would represent the difference on the current suffix. Charge an endpoint in a smaller old component, which at least doubles. A vertex is charged once at most per insertion by the matching, proving the bound. This is [L, (3)] with the same proof for general differences, rather than a single label minus one.

On any intact line, for a label z at one position define its degree at time i using triples on that line through i. Take all triples whose label at this position agrees with z on the current suffix. The degree is the maximum matching size of their pairs of **raw labels** at the other two positions. It is nondecreasing. Group degrees of occurrences by dyadic ranges $`[D,2D)`$. Two consequences from [L, §2] are used below:

1. Columns in such a class can be represented on their required suffixes by a common space of dimension $`O(NL_0/D)`$, applying the matching bound and adjoining the constant.
2. The line itself has $`O(ND)`$ templates for such occurrences, each giving all three entries affinely on the suffix from that occurrence. For each raw z take its last occurrence in this class; the endpoints of a maximum matching there cover all the required pairs and number less than $`4D`$. Name a template by z and a covered partner including its position. Recover the remaining entry as one minus the two named entries. Thus the templates keep z itself.

## 3. Two full rows: name the root by one bit

Use the two rows as in [L, §2.2], renaming the colors (positions within a row) to make the target colors zero in the left row and one in the right row. Group by dyadic degrees D and E of these two color indicators on the respective lines. Consider a group of w clauses. After exchanging the two rows and simultaneously interchanging colors zero and one if necessary, assume $`D\le E`$. The exact target product gives

```math
                              w\ll N^2 L_0^2/(DE).                    \tag{3}
```

Group the clauses by their left templates X, of which there are $`O(ND)`$. For each pair in one such group take the first clause as the root and the later one as the end. Give the pair the name of the **raw label of color two in the right row of the root**. It need not be included in an encoding of that right row.

At the end's witness the left template has color zero, the end's right row has color one and the root's right row necessarily has color two. Two possible roots of a given end cannot have the same name: at the later root's own witness the earlier root would have to have color two, while the later root has color one. This uses that both have the same left template, valid at that witness.

Now fix a name across all these pairs, with possibly different left templates. At the end's witness the named bit is one. Thus every earlier pair with that name also has its root's right row of color two at this witness. Its left template has color zero or one. The earlier end's right row therefore cannot have color one, as otherwise the earlier end would be a target as well. So the ends' right color-one bits are triangular for this fixed name. By their E degree they cost $`O(NL_0/E)`$ in dimension. There are at most N names. If $`d(X)`$ denotes the number of clauses of the group with left template X, this proves

```math
       \sum_X {d(X)\choose2}\ll N^2 L_0/E,\qquad
                w^2\ll ND\big(w+N^2 L_0/E\big).
```

By (3) and $`D\le E`$, this gives $`w\ll N^{3/2}L_0`$. Two full columns are identical by transposition. This handles also any seven positions with the two holes on the same line.

## 4. Two separated holes: the shared difference

Put the holes at 11 and 22, writing the seven retained entries as

```math
                 \begin{pmatrix}
                   * & u & x\\
                   v & * & x'\\
                   y & y' & z
                 \end{pmatrix}.
```

We use the same letters for positions, labels, and their bit columns. From the two expressions for entry 11, we have the following identity on the suffix from the clause:

```math
                             x-y=v-u.                                \tag{4}
```

Group by dyadic degrees A, B of z in the last column and last row and D, E of x and y there respectively. Put

```math
                   p=\min(D,E),\quad q=\max(D,E),\quad
                             C=\max(A,B).
```

The length w of the group satisfies

```math
                            w\ll NpC .                               \tag{5}
```

Indeed with x as the first designated label take its $`O(ND)`$ last-column templates. At the last use of a given template in the group all its earlier z labels agree on the suffix. Thus the last-row pairs with this template are covered by $`O(B)`$ raw partners by that last z degree. The partners and template together specify both x and y on each required suffix, at cost $`O(NDB)`$ products plus $`O(N)`$ affine terms. Reverse the count to obtain $`O(NEA)`$ as well. This is [L, (5)].

Within this group in chronological order put in the edges $`u v`$ of a bipartite graph on the raw labels, allowing repetitions. Distinguish edges by **component size immediately after insertion**.

### Components of size at least p

When a component first reaches size p without absorbing a component already that large, choose one label in it as root. At most $`N/p`$ such roots are needed, since the sets of vertices at those first reaches are disjoint. For $`p=1`$ just use all labels as roots from the outset. In any component of size at least p a path to a chosen root expresses each bit column on the current suffix as that root plus or minus a sum of edge differences. By (4) all these differences lie on the current suffix in the sum of the two spaces for x and y in §2, since only edges already inserted in this group are used. Thus u on these edges costs dimension $`O(NL_0/p)`$. Pair u with z, which costs $`O(NL_0/C)`$. If $`w_+`$ counts these edges then

```math
                    w_+\ll N+{N^2 L_0^2\over pC}.
```

Combining this with $`w_+\le w`$ and (5) gives $`w_+\ll N^{3/2} L_0`$: use (5) if $`pC\le\sqrt N L_0`$ and the displayed bound otherwise.

### Smaller components

There are at most $`Np`$ **distinct** raw pairs uv at such steps, even though an arbitrary pair might be used many times. Indeed for a fixed u all the neighbors first seen at such steps are already together at its last such step. Put

```math
                           T=\sqrt N L_0/q .
```

For each uv keep the graph of corresponding raw pairs xy seen at its small-component steps up to and including the current one. At each step at which its matching number is at least T, (4) gives representations of $`v-u`$ of size at least T, so these differences have suffix representatives of dimension $`O(NL_0/T)`$ by §2. For $`T<1`$ use the same bound trivially; for $`T>N`$ there are no such steps. Over the bits,

```math
               xy=x-x(v-u)=y+y(v-u).                               \tag{6}
```

Use the expression with the higher-degree factor among x and y. The target formula with product xy bounds the number of these steps by

```math
                         O(N+N^2 L_0^2/(qT))
                             =O(N^{3/2}L_0).
```

For the remaining steps the matching number is below T. If any exist, take for each uv the endpoints of a maximum matching at its last such step. These fewer than $`2T`$ labels cover all its xy pairs at the indicated steps. Naming uv and one covered label suffices for the product xy by (6), using just the difference of the two specified bits. There are $`O(NpT)`$ such products, so this costs

```math
                           O(N+NpT)=O(N^{3/2}L_0)
```

steps. This argument does not require either u or v to be a target one.

Since $`p\le q`$, the cost per dyadic group is $`O(N^{3/2}L_0)`$, proving (2) after summing $`O(L_0^4)`$ groups. $`\square`$

## 5. Passing to the chain bound

For completeness, here are the parameter checks for using the ordered projection principle. Fix any sufficiently small $`\epsilon>0`$ and select an ordered sublist maximizing $`t/m^{6/5+\epsilon}`$, with t clauses and m position labels. Assume that the ratio is at least one for arbitrarily large m. Then the original degrees satisfy $`d_x\ge D_*=t/m`$, while $`t=O(m^2)`$. Use [L, (6)]:

```math
 a=\epsilon/2,\quad \delta=m^{-a},\quad
 R_*=\sqrt t\,m^{\epsilon/4},\quad s_*=\sqrt t\,m^{\epsilon/8},
                       \qquad M=9t.
```

With $`v=\sum_{x\in U}d_x\le R_*`$, the number of clauses having two distinct simple cycles in U in the row-column graph is at most

```math
        O\big((v/D_*)^{3/2}\log^5(2m)\big)\le\delta v .
```

Indeed the union contains two full rows, two full columns, or at least seven positions, as in [C, §3], so apply (2) for finitely many choices. Also

```math
        R_*^{1/2} D_*^{-3/2}
           =m^{3/2+\epsilon/8} t^{-5/4}\le m^{-9\epsilon/8}.
```

This is the only local counting hypothesis in [L, §§3–6]. With the same scales there, reverse maintenance deletes $`o(t)`$ clauses and installs mark supports of total cardinality $`O(Mm^{4\kappa_J}/D_*)=o(t)`$, since $`D_*\ge m^{1/5+\epsilon}`$ and $`\kappa_J=a^2/10^9`$. The lifetime bound [L, (15)] gives a single residual space of dimension

```math
      O\left((1+\log M)^2 M m^{a/6+4\kappa_J}/s_*\right)
                           =o(\sqrt t).
```

The permanent quadratic account of [L, §6] therefore puts triangular tests of rank $`t-o(t)`$ in a space of dimension $`o(t)`$, a contradiction. This proves Theorem 1. $`\square`$

## 6. An obstruction for the two-row input

The exponent in (2) cannot simply be decreased for the two-row version. Here is a direct example for any prescribed target. Use a finite projective plane of prime order q, for instance the points and lines of $`\mathbb F_q^3`$ in projective coordinates. Its bipartite incidence graph has $`q^2+q+1`$ vertices on each side and degree $`q+1`$, with no four-cycle since two points determine one line. Give each vertex three private bits for a row, and each edge a clause on its two endpoint rows and a fresh third row. Thus the two retained rows use only $`6(q^2+q+1)`$ labels.

For a chosen incidence give the endpoint rows colors zero and one respectively, in the notation of §3. Give all their other neighbors color two; there are no edges between these two sets by the four-cycle condition. Give all remaining left vertices color one and remaining right vertices color zero. Every edge has unequal colors, only the chosen edge gives the prescribed ordered pair, and each private row can be filled to complete the permutation. This yields $`\gg N^{3/2}`$ edges even under the unordered witness requirement in Lemma 2. The third rows are not free in (1); the example shows sharpness only for the projection estimate.
