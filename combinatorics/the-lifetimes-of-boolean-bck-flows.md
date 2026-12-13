# The lifetimes of Boolean BCK flows

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　九位 BoolBCK 的 $`16/13`$ 次幂也适用于约束链及任意权重。难点是沿时间不断有旧方向消失、新方向出现，逐时估计维数再求和远远不够。这里按一段时间内新增的支撑体积收取消失费。关键的局部估计是把任意支撑集扩大不到一倍，使未纳入的每个符号部件都有一定比例露在外面；此后只需对已纳入的部件正交。两个递增空间同时选基，每条寿命按第一次横跨的二分段收费，就不会为每个时刻重新计算维数。

## 1. Ordered witnesses

BoolBCK is the predicate on nine bits accepting the three-by-three permutation matrices other than the identity. We allow any subset of the permutation matrices as the set of accepted words. A clause names nine Boolean variables in order, possibly with repetitions. Write L for the greatest length of a list on n variables in which each clause has a witness satisfying all earlier clauses but not that one.

**Theorem 1.** In this setting,

```math
                 \operatorname{NRD}(n)\le L(n)\le n^{16/13+o(1)} .
                 \tag{1}
```

In particular a list with arbitrary nonnegative weights has a reweighted sublist of size at most

```math
                         \varepsilon^{-2} n^{16/13+o(1)}
```

preserving the total weight of **violations** within relative error $`\varepsilon\in(0,1)`$ on every assignment.

Here NRD requires a witness satisfying all *other* clauses. The ordering counts strict decreases of solution sets. For the weighted assertion take the binary code of violation patterns after merging duplicates. It has at most $`n^9`$ coordinates and any triangular witness submatrix with diagonal ones has order at most L. Apply [Brakensiek and Guruswami, Theorem 1.3](https://arxiv.org/pdf/2411.03451#page=7). This is an existence statement.

[Brakensiek et al., Theorem 1.2](https://arxiv.org/pdf/2610.38664v1#page=3) give a non-redundancy bound of $`O(n^{3/2}\log^{5/2} n)`$ for BoolBCK. The [growing-core argument](boolean-bck-by-growing-cores.md) gives exponent $`4/3`$ on chains. We use the notation and estimates of [Intersecting cycles in Boolean BCK](intersecting-cycles-in-boolean-bck.md), hereafter [C], where the exponent $`16/13`$ was obtained for unordered witnesses. The two changes needed are in the counting of intersecting cycles and in the final dimension argument. The latter works with persistent signs as in the [ordered area argument](the-exponent-of-bck-nonredundancy.md), but needs a bound on their **local** effect.

As in [C, §1] discard at most $`n+1`$ clauses whose witness fails a row or column equation on its own clause: one wrong affine equation per such clause has triangular evaluation with nonzero diagonal. Split the rest into at most six sublists by the forbidden permutation $`\pi`$ produced by each witness on its own clause. Use separate copies of variables for each position, at most $`9n`$ labels in all. Number one sublist in its given order. Witness i now gives permutations on the prefix through i, equal to $`\pi`$ there only at i. This passes to ordered sublists.

Write $`X_z`$ for the bit of a label z. For any two positions in different rows and columns the target indicator equals plus or minus their product up to affine terms on permutations, by [C, (2)]. On any seven positions or any two full rows or full columns the affine terms can use just these positions. Unless specified otherwise, a column of bits below lists the values of one label across the witnesses, not the entries in a geometric column of the matrix. A formula for clause i need only hold on the **suffix** of witnesses from i on. If such formulas use a common function space on all witnesses, its dimension bounds the list size by triangular evaluation.

## 2. Suffix matchings

**Lemma 2.** Suppose there are at most N labels on seven specified positions, or on two full rows or two full columns. Then the list length is

```math
                  O\big(N^{8/5}\log^{4/5}(2N)\big).
                  \tag{2}
```

The entire proof uses only the positions in question. For each intact line of three positions, consider the triples on that line in clauses through time i. Two labels at the same position are equivalent at time i if their bit columns agree on the suffix of witnesses from i. Equivalence classes can merge but not split. For a label z of the line, let $`d_i(z)`$ be the maximum matching size among the pairs of **raw labels** in the other two positions of these triples, using all triples through time i whose label at the first designated position is equivalent to z at i. Thus $`d_i(z)`$ is nondecreasing. In particular it counts matchings from possibly different earlier representatives of z. Degrees will be used on a fixed line and position at a time.

For $`1\le D\le N`$ there is a space of functions on all witnesses of dimension

```math
                            O(N\log(2N)/D)                           \tag{3}
```

that can represent the column of every z on the suffix from i whenever $`d_i(z)\ge D`$. The representation can change with the suffix. To prove this, process the first time each label becomes eligible, breaking ties arbitrarily. Keep the constant and, only when the column cannot yet be represented on this suffix, add it as a pivot using the original full column. Thus all the later requirements for that label are met.

When adding a pivot z, insert its matching of size D into a graph on the other two raw position classes. Orient all edges from the first class to the second, assigning the bit columns to the first class with a minus sign and to the second with a plus sign. The difference (first minus second) on each new edge is $`X_z-\mathbf1`$ on this suffix. Every old edge still has its prescribed earlier pivot difference on the suffix. Therefore each new edge joins different **old** components, since a path inside one old component would express this pivot by the old ones. The edges inserted together need not be independent. Charge each to an endpoint in a smaller old component. Each vertex is charged at most once in a round by the matching property, and its component size at least doubles whenever charged. This proves (3).

For a low degree we will use the converse counting device. Among occurrences of a particular raw z with $`d_i(z)<2D`$, take the last such time. A maximum matching then gives a vertex cover of size less than $`4D`$ by its endpoints. Every occurrence in question uses a pair hit by this cover, by monotonicity. Encode that occurrence by z and a chosen covered partner, including its position. Such a **template** gives the entire line affinely on the suffix from the occurrence: subtract the two bits from one to get the third. In particular a single template, once used, has a well-defined color (the position of the one) at every subsequent witness. We need only $`O(ND)`$ templates in all for this line and dyadic class.

### 2.1. Two holes in different rows and columns

Take the holes at $`(1,1),(2,2)`$. With $`z=(3,3),\,x=(1,3),\,y=(3,1)`$ denoting positions and also the labels used there, group the clauses by four dyadic degrees at their own times:

* A and B for z in the last column and last row;
* D and E for x in the last column and y in the last row.

Each dyadic number denotes the interval from that number up to but not including twice it. With $`L_0=\log(2N)`$, a group of size w satisfies

```math
 w\ll N+N^2 L_0/\max(A,B),\qquad
 w\ll N+N^2 L_0^2/(DE).                                              \tag{4}
```

Indeed pair z with position $`(1,2)`$, or x with y, in the product formula of §1. For the high-degree columns use (3), retaining the common affine terms without compression.

We claim also

```math
                          w\ll N+\min(NDB,NEA).                       \tag{5}
```

Use $`O(ND)`$ last-column templates at x. Fix one template and look at its last occurrence in this group, at time j. All z labels used with it are equivalent at j, including when z is the recovered bit of the template. Thus **all** the corresponding last-row pairs of raw labels are in the graph with matching size below $`2B`$ defining $`d_j(z)`$ on that row. Take a cover of size below $`4B`$. A last-column template and a covered partner in the last row specify x and y on the required suffix, since z is known from the first template. Even when the cover has been chosen at j, the affine recovery uses the two actual entries of the earlier occurrence at its own time, not an identification made only at j. Hence the possible product formulas for x times y cost $`O(NDB)`$ in dimension, in addition to $`O(N)`$ affine terms. The reversed count proves (5).

### 2.2. Two full rows

Use a common renaming of the three colors so the target puts its ones in positions zero and one of the first and second rows, respectively. Group by dyadic degrees D and E of the raw labels of these two bits in their respective rows. For a group of w clauses use their templates, giving a bipartite graph with $`O(ND)`$ left and $`O(NE)`$ right vertices. Each clause names its two templates. At each witness on the prefix all earlier vertices have their well-defined colors and adjacent vertices have distinct colors; the pair $`(0,1)`$ occurs at the target only. The graph is simple: a repeated edge could not be detected at its second occurrence. Since the two specified bits in the templates are the raw labels defining D and E, their product gives by (3)

```math
                            w\ll N^2L_0^2/(DE).
```

Fix a right vertex Y. Use paths $`Y-X-Y'`$ for which the second edge is **later**. At the witness for that second edge X has color zero and Y has color two, since the earlier edge is not the target. Thus every neighbor of Y already seen has color zero or one. For each earlier such path its far endpoint cannot then have color one: its middle vertex would have color zero and its second edge would give an earlier target. Our own far endpoint does have color one. The second edges of these paths with fixed Y are distinct. Their far-end bits are therefore triangular, and (3) at those times bounds the number of paths by $`O(NL_0/E)`$. Summing over Y gives

```math
                        \sum_X {d(X)\choose2}\ll N^2 L_0 ,
```

where the degree is in the template graph. By Cauchy and the bound on w,
$`w^2\ll N^3 L_0 D`$; reversing sides gives the same with E. This completes all the group inequalities of [C, §2], with only absolute constants changed. Multiplication and the dyadic summation there give (2). $`\square`$

## 3. Reverse maintenance

We recall the estimates from [C] and specify what is stored. Fix a sufficiently small $`\epsilon>0`$. Choose a nonempty ordered sublist maximizing $`t/m^{16/13+\epsilon}`$, now writing t and m for its length and number of labels. Suppose the ratio is at least one for arbitrarily large m. The target product formula gives $`t=O(m^2)`$, and the original degrees satisfy $`d_x\ge D=t/m`$. Let

```math
 \begin{gathered}
 M=\sum_x d_x=9t,\quad |U|_d=\sum_{x\in U} d_x,\quad
 L_1=\log m,\quad \|f\|_p^p=\sum_x d_x|f_x|^p,\\
 a=\epsilon/2,\qquad \delta=m^{-a},\qquad
 R=\sqrt t\,m^{\epsilon/4},\qquad s=\sqrt t\,m^{\epsilon/8}.
 \end{gathered}                                                       \tag{6}
```

Use these same weights after all deletions. A clause is double in U if the positions with labels in U contain two distinct simple cycles as edges of the row-column graph $`K_{3,3}`$. By Lemma 2 the count on $`|U|_d\le R`$ is at most $`\delta |U|_d`$, exactly as in [C, (7)]: the union contains seven positions or two full lines of the same direction. This bound is on the original list.

At any stage I is the list still present and E is the space of functions giving a flow (zero row and column sums) on every clause of I. A sign has entries $`0,1,-1`$, and its cost is the number of clauses of I where it fails to give a flow. A mark has an initial sign and an active restriction, whose support can only shrink. It has an **original volume** v at most s and is entered in the bin for that volume. Use precisely the scales $`b_0,J,q_i,\kappa_i,\alpha_i,\eta,\theta`$ of [C, (9)], in particular

```math
 Q=\sum_{i=0}^J q_i\le m^{2\kappa_J},\qquad
 \kappa_J=a^2/10^9,\quad
 \eta=m^{-a^2/10^5},\qquad\theta=m^{-a^2/5000}.
```

Apply the maintenance of [C, §4] as follows.

1. Keep all active signs exact, resolving overflows by the higher-threshold operation. Split the active supports into parts as there. Thus the graph of the active cycles has no edges between distinct parts, and on each part any cut has at least $`\eta`$ times the smaller side's d-volume in edges. The active sign restricted to any part is exact.
2. In a normal, fully split state look for **any** sign of volume $`0<v\le s`$, cost at most $`\theta v`$, which would keep at least $`v/L_1^{10}`$ after initial trimming against the earlier active marks. If one exists install it, applying both the initial and reverse trims of [C] and returning to step 1. Otherwise stop this round of maintenance.
3. As a permanent space K, keep the span of the active signs restricted to parts, recording all such signs at every fully repaired state. Do not discard the earlier records on a trim or split. Every record stays exact on all subsequent lists, so $`K\subset E`$ and both spaces only grow. Only the active parts, not all these records, count towards the multiplicity Q.

Start on the whole list. On stopping maintenance, if any clause remains, record this as a test state and remove the largest remaining index as a tested clause. Restore maintenance and continue until the list is empty. Thus at every test state no sign passes step 2.

For clarity, the estimates used from [C] are unaffected by these extra deletions. An exact flow on the current list satisfies [C, (8)], using only the original double bound. Trimming a mark pays for all newly invalid clauses on one union of volume at most $`(1+1/\alpha_i)v`$, and splitting is charged on halving parts. Arbitrary deletions may necessitate further splitting but never join parts or invalidate a sign. Multiplicity control and the reverse-trimming charges in [C, (10)] use only the active supports, and so apply to the whole history. In particular the procedure terminates, maintenance deletes $`o(t)`$ clauses, and the sum of original volumes of marks is bounded by

```math
                      \sum_i T_i\le M m^{4\kappa_J}.                \tag{7}
```

The sum of original support cardinalities is $`o(t)`$ by division by D. Steps 1 and 2 do not use any rank lower bound.

## 4. Local loss of directions

For a set V of labels put $`E(V)=\{g\in E:\operatorname{supp}g\subseteq V\}`$. Write $`q:E\to E/K`$ for the quotient map at a test state. The following is the estimate that allows a change of time.

**Lemma 3.** In every test state and for every V, including sets much larger than R,

```math
                   \dim q(E(V))\le {2m^{a/6}\over s}\,|V|_d .          \tag{8}
```

**Proof.** Enlarge V as follows. Whenever an active part W is not yet contained in the set but the volume of its intersection with the set is at least $`(1-1/(2Q))|W|_d`$, adjoin all of W. Each part is used at most once. The total volume added is at most the sum of $`|W|_d/(2Q)`$ over the used parts, hence at most half the final volume by multiplicity. Call the enlarged set A. Thus

```math
        |A|_d\le 2|V|_d,\qquad
        W\not\subseteq A\ \Longrightarrow\
                     |W\setminus A|_d>|W|_d/(2Q).                   \tag{9}
```

Let $`K_A`$ be spanned only by current signs restricted to parts contained in A. Then $`K_A\subset K\cap E(A)`$. It suffices to bound the dimension of

```math
                        H_A=E(A)\cap K_A^\perp
```

using the d-inner product. In particular we do not need an orthogonal projection away from all current and past signs to preserve support.

First suppose r is a sign supported in A of volume $`0<v\le s`$ and cost at most $`\theta v`$. It is rejected by step 2. We need the conclusion of [C, Lemma 3] with $`K_A`$ in place of the whole sign space. Here are the details. Simulate the initial trimming. On each trimming sign u, take the part of r removed at this step, extended by zero on the rest of that sign's active support; call it $`r_u`$. On each graph part W of u round $`r_u u`$ to its most frequent value by d-volume in $`\{-1,0,1\}`$. Before multiplying back by u, the **sum** over all parts of the volumes changed is

```math
               \ll {Q\over\eta}
                   \big(\theta+\delta(1+1/\alpha_i)\big)v,            \tag{10}
```

by the cut estimate in [C, Lemma 3]. Indeed the product is constant on every cycle clique except on clauses failing r or double in the one union of the trimming supports with that of r; a clause occurs in at most $`9Q`$ of the graphs. The small union here uses the bin i of v, not the possibly large A.

On every part not contained in A instead round to zero. Whenever this alters a previous nonzero choice, that previous choice already had discrepancy on at least $`|W|_d/(2Q)`$, since $`r_u`$ vanishes outside A. Thus (10) increases by a factor at most $`2Q+1`$. Multiplying back by u and summing gives an integer-valued $`h\in K_A`$. As multiplicity costs at most Q in the squared norm, the squared error on the sum of the removed pieces is

```math
               \ll {Q^3\over\eta}
                   \big(\theta+\delta(1+1/\alpha_i)\big)v
                    =o(v/L_1^{10}).
```

The untrimmed residue has volume less than $`v/L_1^{10}`$. We obtain

```math
                             \|r-h\|_2^2\le 2v/L_1^{10}.             \tag{11}
```

We claim that any unit 2-norm $`g\in H_A`$ has

```math
                        c=\|g\|_\infty <m^{a/12}/\sqrt s .           \tag{12}
```

Otherwise take $`\lambda=c m^{-a/12}`$ and $`P=\lceil120/a\rceil`$; the threshold at $`\lambda`$ has volume at most $`\lambda^{-2}\le s`$. By the calculation in [C, §6, (14)], using $`M\lambda^P\ll m^{-8}\|g\|_P^P`$, some threshold $`r=\sigma_u(g)`$ with $`u\ge\lambda`$ has volume v and

```math
       0<v\le s,\qquad \operatorname{cost}(r)\le\theta v,\qquad
                             u^P v\ge\|g\|_P^P/(30L_1).
```

This sign is supported in A. Apply (11). With $`P'=P/(P-1)`$, orthogonality and integrality give

```math
 uv\le\langle g,r-h\rangle_d\le
 \|g\|_P(2v/L_1^{10})^{1/P'}
 \le uv(30L_1)^{1/P}(2/L_1^{10})^{1/P'}=o(uv).
```

This contradiction proves (12). Summing the squared norms of evaluation on $`H_A`$ with weights $`d_x`$ over A gives its dimension. Now (12) and (9) give (8). $`\square`$

## 5. Counting lifetimes

Index the test states by $`i=1,\ldots,l`$ in **reverse-processing order**, so $`E_i`$ and $`K_i`$ are increasing. Put $`E_0=K_0=0`$ and $`K_{l+1}=E_l`$ for bookkeeping, with no new clauses. Write $`U_i`$ for a set such that

```math
          K_i\subseteq K_{i-1}+\mathbb R^{U_i}\quad(1\le i\le l),
          \qquad
          \sum_{i=1}^l|U_i|_d\ll(1+\log M)M m^{4\kappa_J}.           \tag{13}
```

Here functions on a label set are extended by zero. For the first state and between each consecutive pair, include in $`U_i`$ the supports of all newly installed marks. Also include all labels removed from previously active supports, and the smaller side of every split made in that interval. This suffices: restriction of an active part changes its sign by a vector on the removed labels, and on splitting a part the larger child's sign is the parent minus the smaller child's sign. By refining the partitions as in [C], the other signs need not be newly charged. Removed volume is paid at most once per mark and label, and a smaller side at most $`1+\log_2 M`$ times. This proves (13) by (7).

For $`i<j\le l`$ let $`V_{ij}=\bigcup_{i<r\le j}U_r`$. If a direction present in $`E_i`$ has entered $`K_j`$, subtracting some element of $`K_i`$ supports it in $`V_{ij}`$, by (13). The result still belongs to $`E_i`$. Thus (8) gives

```math
   \dim(E_i\cap K_j)-\dim K_i
                  \le {2m^{a/6}\over s}\sum_{i<r\le j}|U_r|_d.       \tag{14}
```

Choose a common basis for the two flags $`E_i,K_j`$ in $`E_l`$, so every member of either flag is spanned by basis vectors. For instance at each stage of the first flag, extend the basis by lifting a basis of its new quotient adapted to the induced second flag, lifting each vector inside the first intersection where it is available. This spans all intersections by induction. For each basis vector take the first index b in the E flag and the first index d in the K flag at which it occurs. Then $`b\le d`$. We count only vectors with $`b<d`$, namely those needed outside K at some test.

Those with $`d=l+1`$ number at most $`2m^{a/6} M/s`$, by (8) at l. Bisect the integer interval $`[1,l]`$ recursively into two nearly equal halves. Charge every remaining pair $`b<d`$ to the unique split separating its two indices for the first time. For a node with right endpoint j split after i, all vectors charged there are in $`E_i\cap K_j`$ but not in $`K_i`$. Their number is bounded by (14) since the basis is simultaneous. The right halves at each depth are disjoint. Hence, using (13), all vectors with $`b<d`$ together span a **single** space H of dimension

```math
 \dim H\ll {m^{a/6}\over s}(1+\log M)^2 M m^{4\kappa_J}
          =o(\sqrt t).                                               \tag{15}
```

Indeed $`a/6-\epsilon/8=-\epsilon/24`$. At every test,
$`E_i=K_i+(E_i\cap H)`$. No compatibility between successive orthogonal complements is claimed.

## 6. The permanent quadratic account

Let W be the symmetric product map of [C, §5] on all t clauses, using fixed positions in distinct rows and columns. At test i the centered witness, obtained by subtracting $`1/3`$ on every label, lies in $`E_i`$ on the current list. On this list its target indicator is one at the tested clause and zero on all other remaining clauses. By the product formula and the decomposition in §5, this vector lies in the restriction of the sum of three spaces:

* a fixed affine evaluation space of dimension at most $`m+1`$, allowing an arbitrary function summed over the labels of each clause and a constant (position classes are disjoint);
* $`\operatorname{span} W(H,H)`$, of dimension $`o(t)`$ by (15);
* a single space of dimension $`o(t)`$ sufficient for all $`W(K_i,E_i)`$ on their respective lists.

For the last assertion, give each mark, with original sign u and original support U, one permanent linear map on functions on U. On a clause where u alternates on a simple cycle, use the values of the input on that cycle to recover a flow linearly when possible, extending the recovery linearly to all inputs. This is possible since the complement of any cycle of $`K_{3,3}`$ is a forest. Output the product W there with first argument u and second the recovered flow. On all other clauses output zero. This map is defined on all t clauses, even those deleted before the mark was created. Every later record w of this mark is a restriction of u, and on a surviving clause it either keeps the entire cycle or none, since both are exact. For $`f\in E_i`$ take the input equal to f on the support of w and zero elsewhere in U. The prescribed output on the current list is exactly $`W(w,f)`$. Hence the total dimension cost is at most the sum of all original support cardinalities, $`o(t)`$ by §3.

Choosing extensions from this one sum of spaces at each test now gives $`t-o(t)`$ linearly independent vectors by triangular evaluation, since all later tests in reverse-processing order are still present. This contradicts the dimension bound and proves (1). $`\square`$

The use of (14) is essential here. An instantaneous dimension estimate alone need not bound the number of different directions seen during the run. Conversely, paying only at the first separation of two endpoints would not help without a local bound: it is the **volume of sign changes in the right half**, rather than the number of clauses at that node, that telescopes over a depth.
