# Two visible entries of a punctured permutation

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　从三阶排列阵抹去一格后，还能否沿用整阵的圈论证？困难在于某些四圈只剩三个变量，两个不同的排列看上去完全一样。把禁词中两个取值为零的格选作观测点，就能让重合只发生在无须区分的情形。其余六格分成两张图，观测值给出图上的差分。逆着时间拆稀疏割，同时保住几乎全部约束和每一层的差分估计。两种穿孔的相对不可删数因此都有 $`n^{4/3+o(1)}`$ 上界；添一道开关后，两种九位谓词都有 $`n^{7/3+o(1)}`$ 上界。

## 1. The two bounds

Erase one specified position of a three-by-three permutation matrix, reading the eight remaining bits in row order. Let Q consist of all six resulting words, let P omit one of them, and set

```math
                      R=(P\times\{0\})\cup(Q\times\{1\}).
```

Thus the last argument is a switch, not the erased entry. In the notation of [Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, §§1 and 5.2](https://arxiv.org/pdf/2610.38664v1#page=20), omitting the punctured identity and erasing position $`(3,3)`$ or $`(3,2)`$ gives respectively $`R_1,R_2`$.

A list on n Boolean variables has **relative length** t for $`P\mid Q`$ if it has t clauses, each specifying an ordered eight-tuple of variables, and for every j there is an assignment giving an output in P on every earlier clause and in $`Q\setminus P`$ on clause j. Write $`L(P\mid Q,n)`$ for the maximum. Requiring P on all other clauses instead gives the [relative non-redundancy number](https://arxiv.org/pdf/2610.38664v1#page=7). Write $`L(R,n)`$ and $`\operatorname{NRD}(R,n)`$ for the ordinary versions with the full Boolean cube as comparison predicate.

**Theorem 1.** With $`F(n)=\exp\!\big(O(\sqrt{\log(2n)\log\log(4n)})\big)`$, we have

```math
   \begin{aligned}
   \operatorname{NRD}(P\mid Q,n)&\le L(P\mid Q,n)\le n^{4/3} F(n),\\
   \operatorname{NRD}(R,n)&\le L(R,n)\le n^{7/3} F(n).
   \end{aligned}                                                    \tag{1}
```

Constants are absolute. Both assertions allow repetitions of a variable in a clause.

[The cited paper, Corollary 5.3 and Theorem 5.5](https://arxiv.org/pdf/2610.38664v1#page=20), gives non-redundancy upper exponents $`5/3,8/5`$ before the switch and $`8/3,13/5`$ after it, up to logarithms; the lower exponents reported there are $`6/5`$ and $`11/5`$, respectively before and after. The gaps remain open. The proof below develops the projection argument of [Boolean BCK by growing cores](boolean-bck-by-growing-cores.md) but includes all that is needed here. In particular we do **not** supply a new variable for each missing entry and count those variables in the original budget.

## 2. Which cycles detect the missing word?

Consider a relative list of length t and fix one witness at each step. Give every variable separate copies by position, using the same copy in a given position throughout. There are $`m\le8n`$ labels; witnesses give the same bit to all copies of a variable. Index the positions by

```math
                      \begin{pmatrix}
                       x & a & s\\
                       b & y & u\\
                       w & v & *
                      \end{pmatrix}.                                  \tag{2}
```

Here we have permuted rows and columns to put the missing cell last and make the two **visible** bits a and b both zero in the omitted permutation $`\pi`$. This is possible because the ones of $`\pi`$ in the upper-left square, whether one or two of them, extend to a matching in that square. Call a position or its corresponding label visible if it is a or b.

On permutation inputs the indicator of $`\pi`$ equals

```math
                    \pm X_a X_b + \text{an affine function of all eight bits}.
                                                                      \tag{3}
```

Indeed the nine entries as vectors on the six permutations have annihilator spanned by the sign character. To annihilate any one entry the values on the two permutations using it must be opposite; these pairs connect every even permutation to every odd permutation. The missing entry is recoverable affinely, and the product in (3) indicates a single permutation, proving the assertion. The same argument works with any two positions in distinct rows and columns. In particular $`t=O(m^2)`$ by evaluating (3) for the clauses on their witnesses: the diagonal is one, with zeros in each earlier clause at a later witness.

Identify positions with edges of $`K_{3,3}`$ on rows and columns. A **flow** has zero row and column sums. Centering any permutation matrix at the matrix of all $`1/3`$'s gives a flow. A real vector on the eight positions is called a flow if it extends to one, necessarily uniquely. If an entry has modulus z positive, it belongs to a simple cycle on which all moduli are at least $`z/9`$, counting any missing edge after extension. Indeed, orient according to sign, using row-to-column for positive. The resulting circulation is a positive combination of at most nine directed cycles, by subtracting the minimum edge value around a simple cycle until no edge remains. One cycle through the specified edge contributes at least $`z/9`$.

**Lemma 2.** Given a simple cycle containing a visible position, drop the missing cell if present. On permutation inputs its retained bits suffice to detect $`\pi`$ by a polynomial in

```math
                1,\quad X_z,\quad X_q X_z\quad(z\text{ retained}),      \tag{4}
```

for *some* retained position q. It need not be the originally specified visible position.

**Proof.** If the cycle misses the erased cell, the complementary graph is a forest: any two rectangles in $`K_{3,3}`$ have an edge in common, and longer cycles cannot be edge-disjoint from another cycle by size. If a six-cycle contains the erased cell, the complement of the retained part is a matching plus one edge, also a forest. Hence in these cases all entries are affine functions of the retained ones, by solving at leaves. Take two retained positions in distinct rows and columns as in (3).

For a four-cycle through a and the erased cell, the retained positions are $`a,s,v`$. Their joint patterns on the six permutations are

```math
                        000,\ 010,\ 001,\ 011,\ 100,\ 100.
```

The duplicated pattern is not the target because $`X_a=0`$ at $`\pi`$. On the first four patterns interpolate using $`1,X_s,X_v,X_sX_v`$, then subtract the value at $`100`$ times $`X_a`$. This gives (4) with $`q=s`$. For b use the transpose. $`\square`$

Consequently, given a set U of labels and a fixed $`q\in U`$, at most $`1+2|U|`$ clauses admit a detector of form (4) on labels in U using q as the common factor. Choose one detector per such clause, even if the cycles are different, and use the triangular evaluation argument on those clauses. We shall apply this statement to the factor q supplied by the lemma, rather than assuming that a fixed visible label always works as factor.

## 3. The two graphs

Let H be any sublist, dropping unused labels. Give a label z weight $`d_z`$ equal to its current number of occurrences, and assume minimum degree $`D\ge1`$. Each clause joins x to s and w in the red graph, and y to u and v in the blue graph. Use all edges with multiplicity. The red and blue vertex sets are disjoint, and their union is precisely the nonvisible labels. Suppose each color has a partition with no edges between parts, and that inside every part A

```math
      |\partial_A S|\ \ge\ \eta\min\{d(S),d(A\setminus S)\},
      \qquad d(S)=\sum_{z\in S}d_z,\quad 0<\eta\le1,                  \tag{5}
```

for every subset S. Here the boundary consists of edges crossing the cut.

Let E be the space of restrictions to visible labels of all real assignments giving flows on H. Write $`\|f\|_{p,d}^p=\sum_z d_z|f_z|^p`$, using just the domain of the function in each norm.

**Lemma 3.** Every $`f\in E`$ has a flow lift h on H such that, simultaneously for all $`p\ge2`$,

```math
                         \|h\|_{p,d}\le (C p/\eta)\|f\|_{p,d}.        \tag{6}
```

**Proof.** Start with any lift. On the red graph give x its value and s and w the negatives of their values. Do the same on the blue graph with y positive and u and v negated. In each clause the differences from the two centers to their neighbors are now

```math
                    -f_a,\ -f_b;\qquad -f_b,\ -f_a
```

by the first two row and column equations. These equations suffice for a lift since the two remaining line sums must agree before filling the hole. Subtract a weighted median in each part from the signed values, then undo the signs. This preserves all four equations and does not change the visible values.

For one part with median zero let g be the positive part of the signed values. Applying (5) to superlevel sets of $`g^p`$ and integrating gives

```math
 \eta\|g\|_{p,d}^p
   \le \sum_{ij\text{ edge}}|g_i^p-g_j^p|
   \le p\left(\sum_{ij\text{ edge}}|g_i-g_j|^p\right)^{1/p}
           \left(2\|g\|_{p,d}^p\right)^{1-1/p}.
```

The last inequality uses Hölder and graph degrees at most twice the occurrence weights. Apply it also to the negative part, sum the resulting p-th power estimates over all parts, and note that each visible occurrence supplies two edge differences. This proves (6). $`\square`$

## 4. The visible projection has small coordinate norms

Write $`M=8t`$ for the number of label occurrences in the whole list. In this section take $`\eta^{-1}=O(\log(2M))`$.

**Lemma 4.** For any H as in §3 and $`f\in E`$,

```math
                   \|f\|_\infty \le {F(m)\over D}\|f\|_{2,d}.          \tag{7}
```

Here and below F may change by absolute constant powers. For any visible label subset Z this implies

```math
 \dim\{f\in E:f|_{Z^c}=0\}\ \le\ {F(m)\over D^2}\sum_{z\in Z}d_z .       \tag{8}
```

**Proof.** Normalize $`\|f\|_{2,d}=1`$, put $`c=\|f\|_\infty>0`$, and take the lift h of Lemma 3. Fix a real $`p\ge2`$ and define

```math
                   \lambda={c\over20 M^{1/p}},\qquad
                   U=\{z:|h_z|\ge\lambda\}.
```

This set includes visible and nonvisible labels. By (6) for exponent two,

```math
                     |U|\ll {\eta^{-2} M^{2/p}\over D c^2}.            \tag{9}
```

Visible occurrences with modulus less than $`9\lambda`$ contribute at most
$`M(9\lambda)^p\le \frac12 c^p`$ to $`\|f\|_{p,d}^p`$. For every remaining visible occurrence with value b in modulus, take the cycle of §2 and its factor q in Lemma 2. Every retained label lies in U and $`b\le9|h_q|`$. Each q can receive charges from at most $`1+2|U|`$ clauses and each such clause contains only two visible occurrences. Therefore

```math
 \begin{aligned}
 \tfrac12\|f\|_{p,d}^p
   &\le 6\cdot9^p|U|\sum_{q\in U}|h_q|^p\\
   &\le {6|U|\over D}\,(9Cp/\eta)^p\|f\|_{p,d}^p .
 \end{aligned}                                                       \tag{10}
```

The second use of (6), this time at high p, avoids a factor for transferring charge from one large slot to another. Cancelling and using (9) gives

```math
                  c\ll {M^{1/p}\over D\eta}\,(9Cp/\eta)^{p/2}.
```

Since $`M=O(m^2)`$, take $`p=2+\sqrt{\log(2m)/\log\log(4m)}`$. This gives (7). To obtain (8) take an orthonormal basis of the indicated subspace for the visible weighted 2-norm. At coordinate z its sum of squared values is the squared norm of evaluation there, at most $`F(m)^2/D^2`$. Summing with weights over Z proves (8). $`\square`$

Only the *projected space* occurs in (8); the lift chosen by medians is not required to be linear.

## 5. Maintaining both partitions on all prefixes

We may assume $`t\ge16m`$. Put

```math
       D=\lfloor t/(8m)\rfloor,\qquad
       \eta={1\over 128(1+\log_2 M)} .
```

We construct a nested sequence of sublists $`H_j`$ of the respective prefixes $`1,\ldots,j`$, each with the hypotheses of §3. For this purpose process the list in **reverse** order. Start with all clauses and one red part and one blue part. At any stage repair the current list as follows.

* If a used label has current degree less than D, delete the clauses incident to it. Drop all unused labels from their parts at all times.
* If a cut in a red or blue part violates (5), using the current occurrences, delete every clause supplying a crossing edge, and split that part along the cut.

Repeat until neither applies. There are no merges. In particular no surviving edge crosses the partition even after further deletions elsewhere. Record the first repaired list as $`H_t`$. From $`H_j`$ remove clause j if present, then repair to get $`H_{j-1}`$. The process terminates, as every split separates nonempty sets permanently and every other nontrivial operation removes a clause.

Over the entire construction the degree repairs delete at most $`Dm`$ clauses. For a split, the cost in clauses is less than $`\eta`$ times the smaller current volume. Charge each label of that smaller side $`\eta`$ times its current degree. Each time a label is charged the current volume of its part drops by at least a factor two, starting at most M and never increasing. Hence the total cost of split repairs is at most

```math
           \eta(1+\log_2 M)M\le t/16 .
```

Here we used that original degrees sum to at most M, even summing over the two graphs. Thus at least $`t-Dm-t/16`$ steps j have clause j in $`H_j`$. Call these steps **tested**; there are at least $`t/2`$.

Write $`V_j`$ for the visible labels of $`H_j`$, and $`E_j`$ for the space of visible projections of its flows, with $`E_0=0`$. The partitions need not be compatible for linear algebra: sublist inclusion alone gives a restriction $`E_j\to E_{j-1}`$. If its kernel has dimension $`h_j`$, use (8) with $`Z=V_j\setminus V_{j-1}`$, and sum using the disjointness of these sets and the original degree bound:

```math
                   h=\sum_j h_j \le {F(m)M\over D^2}.                 \tag{11}
```

For clarity, as in [the full-matrix proof, §4](boolean-bck-by-growing-cores.md), enlarge $`E_j`$ to spaces $`P_j`$ of visible values with $`P_j\to P_{j-1}`$ onto, keeping the kernel dimensions unchanged. Starting at zero, adjoin to $`E_j`$ arbitrary extensions of a basis of a complement of its restriction in $`P_{j-1}`$. Then $`P_t`$ has dimension h, and every element of every $`E_j`$ is the restriction of an element of $`P_t`$.

For a tested j, the centered visible part of its witness on $`V_j`$ belongs to $`E_j`$. Extend this part to $`P_t`$. In each earlier tested clause and clause j itself, the two visible values are therefore unchanged, as those labels all belong to $`V_j`$. In (3) evaluate the quadratic term using the extended values (adding back $`1/3`$), but evaluate the affine terms on the **original witness**. The first matrix of evaluations has rank at most $`\binom{h+2}{2}`$, the second at most $`m+1`$. Their sum is triangular with ones on the diagonal. Thus

```math
               t/2\le \binom{h+2}{2}+m+1,\qquad h\ll F(m)m^2/t .
```

By $`t\ge16m`$ this implies $`t\le m^{4/3}F(m)`$, proving the first part of (1).

## 6. The switch

Choose witnesses in any ordered list for R. First consider stages when the witness fails even Q on the eight entries. As in the product reduction of [the cited paper, §5.2](https://arxiv.org/pdf/2610.38664v1#page=21), Q is detected by degree at most two. In the coordinates (2) the first two rows and first two columns must each sum to one. With those equations the third partial row sum equals the third partial column sum; require their common value z to obey $`z(z-1)=0`$. These conditions suffice by filling in $`1-z`$. At each stage failing Q pick a failed equation. Its polynomial vanishes at all later witnesses on this clause, so at most $`\binom{n+2}{2}`$ such stages occur.

In each remaining stage the switch must be zero and the eight entries must give the forbidden word in Q. Group these stages by their switch variable. Within each group the corresponding witnesses satisfy precisely the prefix requirements for $`P\mid Q`$, since that same switch is zero on every earlier clause of the group under the current witness. This works even if the switch is repeated elsewhere in a clause. Summing the first bound in (1) over at most n groups proves the second.

In particular a weighted list of R clauses admits a reweighted subset of size

```math
                   O\big(\epsilon^{-2} n^{7/3} F(n)\big)
```

preserving the total weight of violations to relative error $`0<\epsilon<1`$ for all assignments, for arbitrary nonnegative initial weights. Merge duplicates and apply [Brakensiek and Guruswami, Theorem 1.3](https://arxiv.org/pdf/2411.03451#page=7) to the code of violation patterns: there are at most $`n^9`$ coordinates, any triangular pattern with diagonal ones gives an ordered list as above, and the logarithmic loss is absorbed in F. The relative bound in the first line of (1) by itself is not an ordinary sparsifier bound for P.
