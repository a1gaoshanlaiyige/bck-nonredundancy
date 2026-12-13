# Independent triangle areas: a nearly linear bound

*Research manuscript, 13 December 2026. Proposed proof; not externally refereed. No priority claim.*

> **导读**　三根向量相加为零，围成一个三角形，记下它的有向面积（一个外积）。从 $`m`$ 根向量中能取多少个面积线性无关的三角形？本文给出 $`m^{1+o(1)}`$ 的上界。因此自由阿贝尔群 $`\mathbb Z^r`$ 的最少顶点数是 $`r^{1-o(1)}`$。这确定了幂指数，不是对数级的匹配。证明的关键是用小支撑符号解消耗外积秩，同时防止许多符号解反复挤进同一坐标：一旦出现拥挤，把这些解调向相加，取一个更高次的阈值，就产生一个更小的符号解，反过来清除造成拥挤的部分。

## 1. Results

There are $`m`$ labels with vectors $`v_x`$ in a real vector space. Select $`t`$ triples of distinct labels, with an ordering for each, satisfying

```math
                 v_x+v_y+v_z=0.
```

Call $`v_x\wedge v_y`$ the area row. Changing the order changes it by at most a sign.

**Theorem 1.** If the area rows are linearly independent then

```math
                  t\le m^{1+o(1)}.
                  \tag{1}
```

One can take $`O(\log\log\log m/\log\log m)`$ for the error in the exponent as $`m\to\infty`$.

The same bound holds for relations with arbitrary signs on the three terms: introduce positive and negative copies of all labels. The statement is a rank bound, since one may start by passing to a basis of rows. It is not a bound for the number of distinct lines, or the number of triples.

**Corollary 2.** A finite simplicial complex X on n vertices satisfies

```math
 \dim_{\mathbb R}\operatorname{im}
 \big(\textstyle\bigwedge^2 H^1(X;\mathbb R)
                       \xrightarrow{\ \smile\ } H^2(X;\mathbb R)\big)
       \le n^{2+o(1)} .
```

In particular the minimum number of vertices $`v(\mathbb Z^r)`$ of a connected simplicial complex with fundamental group $`\mathbb Z^r`$ satisfies

```math
              v(\mathbb Z^r) = r^{1-o(1)}.
              \tag{2}
```

Indeed give both orientations of each edge the vectors of evaluations of a basis of cocycle representatives. The sum around each triangle vanishes. Ordering the vertices and reading corresponding area rows gives columns representing twice the cup products, by graded commutativity. There are fewer than $`n^2`$ labels. The classifying map of a connected X induces an isomorphism in degree one and an injection in degree two since a classifying space can be made by attaching cells of dimension at least three. For the torus the product rank is $`\binom r2`$, giving the lower bound; the linear upper bound suffices for (2).

For comparison, [Frick and Superdock, journal version, Theorem 1.1 and Question 1.2](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2) give the exponents $`3/4`$ and $`1`$ and ask about narrowing the gap. The [first preprint, p. 2](https://arxiv.org/pdf/2109.11952v1#page=2) states a linear lower-bound conjecture. The separate proposed [sublinear construction](sublinear-abelian-vertex-numbers.md) gives $`O(r/\sqrt{\log r})`$. Thus the proposed bounds still leave room below the linear scale. The previous [two-turn argument](two-turns-in-a-triangle-complex.md) uses links and gives exponent $`7/8`$ up to logarithms. Neither manuscript is used in the proof of (1). We work over the reals, not over a fixed finite field.

### The mechanism

We work inside a densest subsystem. A small set of labels then contains few complete triples, in a weighted sense. A heat step on the space of functions of the labels is consequently almost contractive locally even well below exponent 2. This allows a long iteration from a point, cutting off the tail every time. It gives a small sign vector satisfying the equations except at very few triples.

A genuine sign solution has two opposite entries on each triple it meets. Its contribution to area rank, even paired with *every* other solution, costs only the size of its support. We will delete some triples and store such solutions. Repeated overlaps would make this procedure expensive. There are three separate controls:

1. Trim old supports against new smaller ones, and new ones against old supports of no larger scale. The cost for all the trimmings of a support is paid on **one** small union.
2. At a label with too many surviving supports of a scale, align their signs there. A high-power threshold gives a smaller-scale support that is cheap to install and automatically free from interference by previously installed supports of its scale or smaller.
3. If a heat threshold would lose almost all its mass in the initial trimming, approximate it by already available solutions instead. Subtracting these dissipates both norms needed for the iteration.

## 2. Sparse sets and the fixed measure

First prove $`t=O_\epsilon(m^{1+\epsilon})`$ for each $`0<\epsilon\le1`$. Pass to a nonempty subsystem maximizing $`t/m^{1+\epsilon}`$, relabelling its counts as $`t,m`$. It suffices to rule out a maximum at least 1 with m sufficiently large: bounded m gives a bounded ratio. No pair occurs twice by independence of areas, so $`t\le m^2`$. Write

```math
 D=t/m\ge m^\epsilon,\qquad d_x=\#\{T:x\in T\},\qquad M=3t,\qquad
 |U|_d=\sum_{x\in U} d_x,\qquad L=\log m.
```

Every $`d_x\ge D`$, by removing x and its incident triples. Throughout the proof all volumes and function norms are for this **original** measure d, including after arbitrary deletions of triples. Thus $`m\le M\le 3m^2`$.

Use the parameters

```math
 a=\epsilon/10,\qquad \delta=m^{-a},\qquad
 R=M m^{-1/8},\qquad s=M m^{-1/4}.
```

For $`|U|_d\le R`$,

```math
 \#\{T:T\subseteq U\}\le
     D\,\#U\,(\#U/m)^\epsilon\le \delta |U|_d .
 \tag{3}
```

Here $`\#U/m\le 3m^{-1/8}`$. In any such U one may designate a pivot in each internal triple with pivot load at x at most $`3\delta d_x`$. Repeatedly remove a label of current internal degree at most this bound, taking it as pivot for the internal triples removed then. This uses (3) on each remaining set.

Let B sum the three entries on each currently retained triple. It maps the real space of functions of labels into the counting-measure space of functions of retained triples. Put

```math
 A=I-\tfrac13 B^*B,\qquad (B^*h)_x=d_x^{-1}\sum_{T\ni x} h_T .
```

It is a positive semidefinite contraction on $`L^2(d)`$ since $`\|B\|^2\le3`$, fixes $`\ker B`$, and satisfies

```math
                \|Ag\|_2^2\le\|g\|_2^2-\tfrac13\|Bg\|_2^2 .
 \tag{4}
```

In what follows $`p=11/10`$. For any two coordinate restrictions with union of volume at most R, the restricted operator satisfies

```math
             \|1_V A1_U\|_{p\to p}\le 1+C\delta^{1/11}.
 \tag{5}
```

In fact compress to their union. In each complete triple remove the off-diagonal terms between the pivot and each other entry, both ways. The remaining absolute matrix has row sums at most one: the diagonal has lost $`1/(3d_x)`$ per incident triple and we kept at most one partner per incident triple. By weighted symmetry it contracts both $`L^1`$ and $`L^\infty`$. For the removed entries in the pivot rows the absolute row norm is at most $`2\delta`$, and the weighted column norm at most one. For the reverse entries these bounds interchange. Interpolation (or weighted Hölder) proves (5). Without restrictions $`\|A\|_{p\to p}\le2`$ by the same row and column bounds.

For a function g let a threshold at u mean the sign vector

```math
           \sigma_u(g)=\operatorname{sgn}(g)1_{\{|g|\ge u\}},\qquad u>0.
```

Its cost is the number of retained triples on which it fails the equation. For $`g\in\ker B`$ of support volume at most R and $`P\ge2`$, we have

```math
 \int_0^\infty \operatorname{cost}(\sigma_u(g))\,d(u^P)
                 \le (P+1)(3\delta)^{1/P}\|g\|_P^P.
 \tag{6}
```

Indeed, on a triple with ordered absolute values $`c\ge b\ge e`$ we have $`c=b+e`$ and the top two entries, if nonzero, have opposite signs. The integrated cost is at most $`e^P+c^P-b^P\le(P+1)e c^{P-1}`$. Only complete triples in the support matter; bound e by the absolute pivot entry and use Hölder with the pivot load.

For a not necessarily exact g with the same support bound,

```math
 \int_0^\infty \operatorname{cost}(\sigma_u(g))\,d(u^2)
        \le C \big(\|Bg\|_2+\sqrt\delta\|g\|_2\big)\|g\|_2 .
 \tag{7}
```

Indeed the cost per triple is bounded by $`C c(|(Bg)_T|+e)`$, considering separately equal and opposite signs at the two largest entries. Sum by Cauchy using $`\sum c^2\le\|g\|_2^2`$ and $`\sum e^2\le3\delta\|g\|_2^2`$.

## 3. Marks, trimming and overflow

Here are the scales; plenty of room in their separation is convenient. Set

```math
 \begin{split}
 b_0&=a/100,\qquad J=\lceil2/b_0\rceil,\qquad
 \kappa_J=b_0^2/10^5,\qquad
 \kappa_{i-1}=(a/10^5)\kappa_i\quad(1\le i\le J),\\
 q_i&=\lceil m^{\kappa_i}\rceil,\qquad
 \alpha_i=m^{-2b_0-3i\kappa_J}\quad(0\le i\le J).
 \end{split}
 \tag{8}
```

A volume $`1\le v\le s`$ is in bin i if $`m^{i b_0}\le v<m^{(i+1)b_0}`$. These bins suffice since $`s\le3m^{7/4}`$. In particular $`\alpha_i\ge m^{-3b_0}`$.

A **mark** starts with a sign vector of original volume $`v\le s`$. Its bin and original volume never change. Delete every triple failing its equation at entry. It keeps an active support, initially the full support and subsequently only shrinking. The restriction to its active support, extended by zero, will be an exact solution on the retained triples. We call this the active sign. A mark with empty active support is allowed.

**Trimming.** The new mark in bin i is first trimmed against earlier marks of bins $`\le i`$: whenever the intersection of its remaining support with such an active support of original volume w has volume $`>\alpha_i w`$, remove the intersection from the new mark. Repeat until none qualify. This rule is deterministic given a fixed tie breaking; we can simulate its result **before** deciding to insert a candidate. Only insert if at least $`v/L^{10}`$ would remain. In the reverse direction, trim each earlier mark in a strictly larger bin h against the active support of the new mark, removing the intersection if its volume exceeds $`\alpha_h v`$.

Whenever a sign is trimmed, delete just the triples where its restricted equation now fails. A given mark in bin i uses supports with total original volume at most $`v/\alpha_i`$ for **all** its trimmings combined, since each trimming removes fresh volume from that mark. The union of its original support and all those supports has volume at most

```math
                   (1+1/\alpha_i)v\le R.
```

Every triple lost in trimming this mark is internal to that union: a formerly valid nonzero sign on a triple has exactly two opposite entries, and removing just one requires the trimming sign to touch that entry and the third label. Consequently the entire trimming cost of this mark is at most $`\delta(1+1/\alpha_i)v`$ by (3).

After insertion, active supports in bins $`h>i`$ intersect any active support of bin i in volume at most $`\alpha_h`$ times the latter's **original** volume. Within bin i the same bound holds with $`\alpha_i`$ and the earlier mark's original volume. These properties persist by shrinking. Notice that initial trimming is one-way in a tie.

**Overflow.** The normal state is that every label is in fewer than $`q_i`$ active supports of each bin i. Insert only one ordinary mark at a time, at a normal state. If an overflow occurs, take the *smallest* overflowing bin i and any label x in $`q_i`$ of its active supports. In the following construction we insert a new mark in a strictly smaller bin, repeating the overflow rule as necessary. Thus at all times after completed insertions the multiplicities are at most $`q_i`$, including in overflowing bins: an inserted mark increases the multiplicity only in a previously nonoverflowing bin.

Align the $`q_i`$ active signs at x to have value $`+1`$ there, and let g be their sum. Then $`g\in\ker B,\ g_x=q_i`$; its support has volume at most $`q_i s\le R`$. For every $`u>1`$ the threshold support H lies in the union of pairwise intersections of the chosen supports. Thus

```math
             |H|_d\le q_i^2\alpha_i m^{(i+1)b_0}<m^{i b_0}.
```

In particular bin 0 cannot overflow. Take $`P=\lceil16/\kappa_i\rceil`$. As $`\|g\|_P^P\ge m^{16}`$, integrating the threshold volumes just over $`u>1`$ loses at most M from the full integral $`\|g\|_P^P`$. By (6) choose a nonempty threshold with $`u>1`$, of cost at most

```math
   2(P+1)(3\delta)^{1/P}|H|_d\le m^{-100\kappa_j}|H|_d,
   \qquad H\ \text{in bin } j<i .
 \tag{9}
```

Indeed $`a/P\ge a\kappa_i/17`$ and $`\kappa_j\le a\kappa_i/10^5`$. Also $`|H|_d\le s`$ since we passed to a lower bin. Against every earlier mark of bin at most j and original volume w its intersection has volume at most $`q_i\alpha_i w<\alpha_j w`$, by the cross-bin property. It therefore needs **no initial trimming**. It can always be inserted. In particular it contains x, and at least one of the chosen marks must lose x in the reverse trimming since the sum of their intersections with H is at least $`2|H|_d`$.

The proof that all insertions, including cascades of overflows, are finite will use their cumulative volume, not any monotonicity of the list of overloaded labels.

## 4. Splitting and the accounts

Let

```math
                 \eta=m^{-a/10^5},\qquad
                 \theta=m^{-a/5000}.
```

Ordinary insertions will have entry cost at most $`\theta v`$, so in either kind of insertion the cost at entry is at most $`m^{-100\kappa_i}v`$ for bin i.

**Splitting.** Each mark has a partition of its active support, starting with one part. Trimming restricts its partition. For an active sign use its pair graph: a triple that meets its support joins the two active labels of the triple. Split parts along cuts having fewer than $`\eta`$ times the smaller side's d-volume in crossing edges, deleting the triples of the crossing edges. Keep splitting in all marks until no such cut remains, in particular before each ordinary step. Deletions may make earlier parts splittable. They never hurt exactness, and no surviving triple joins distinct parts of an active sign. Hence each active sign restricted to a part is itself an exact sign. This splitting process is finite at any stage and the total splitting cost for a mark, throughout its lifetime, is at most

```math
                         \eta(1+\log_2 M)v .
```

Each time a label is on the charged smaller side, the volume of its part at least halves. There is no multiplicity restriction on lost edges at an individual label, and all the cuts use the unchanged weights d.

**Accounts.** For any finite prefix let $`T_i`$ sum all original volumes inserted in bin i. The following inequalities hold even if the last insertion has triggered more overflows. Immediately after initial trimming each mark retains at least $`v/L^{10}`$. The total volume now active in bin i is at most $`q_i M`$, by multiplicity. Subsequent losses in bin i are only to newly inserted marks of strictly smaller bin; at the arrival of such a mark of volume w it can take at most $`q_i w`$ from bin i. Therefore

```math
           T_i\le L^{10}q_i\big(M+\sum_{j<i}T_j\big),\qquad
           T_i\le M m^{3\kappa_i}.
           \tag{10}
```

The latter follows by induction using (8). As volumes are at least one, this bounds the total number of insertions. By (9), the trimming estimate and the splitting bound, the number of triples ever lost is at most

```math
 \sum_{i=0}^J \left[m^{-100\kappa_i}+
               \delta(1+1/\alpha_i)+\eta(1+\log_2 M)\right]T_i=o(M).
 \tag{11}
```

In particular this applies at every stage, no matter how ordinary insertions are chosen, subject to their entry and initial trimming tests.

**The space already paid for.** In a normal, fully split state let K be the span of active signs restricted to their parts. Any sign u so restricted, of support U, contributes at most $`\#U`$ to the rank of the area map, even paired with the entire solution space. Indeed on each triple it meets we can cycle to put its nonzeros first, and

```math
                      (u\wedge f)(T)
           := u_x f_y-u_y f_x = u_x(f_y+f_x),\quad f\in\ker B.
```

The value is unchanged by cycling by the equations. Thus $`\operatorname{im}(u\wedge\ker B)`$ depends only on the coordinates of f on U. These bounds sum to at most

```math
                    \sum_i T_i/D=o(t).
```

In particular no monotone growth of K is needed.

The area rows are still independent, so the area map on $`\bigwedge^2\ker B`$ has rank equal to the number of retained triples: scalar coordinates of the original vectors are solutions and their wedge columns already have that rank. Decomposing $`\ker B=K\oplus H_0`$ orthogonally for d and using (11) gives

```math
                        \dim H_0\ge \sqrt t/2 .
 \tag{12}
```

## 5. A threshold rejected by trimming

We will need the following consequence of splitting. Suppose r is any sign vector of support S of volume $`v\le s`$, with cost at most $`\theta v`$ at a normal, fully split state. If r would fail the initial trimming test, there is an **integer-valued** h in K such that

```math
                        \|r-h\|_2^2\le 2v/L^{10}.
 \tag{13}
```

The test does not modify the state.

Indeed, simulate the initial trimming of r. Let the active supports used in order be $`U_1,\ldots,U_l`$, with active signs $`u_1,\ldots,u_l`$. Their union with S is a set W of volume at most $`(1+1/\alpha_i)v`$ if v belongs to bin i. On $`U_j`$ put

```math
          r_j=r\,1_{U_j\setminus\bigcup_{h<j}U_h}.
```

Extend by zero. For a pair graph edge of $`U_j`$, the values of $`r_j u_j`$ at the endpoints agree unless the triple fails r or is internal to W. In fact on a valid triple r either vanishes or has two opposite entries. If the pair of r is different from the pair of $`u_j`$, all three labels are in W. If a previous support erases just one of the pair, again all three labels are in W.

Write $`Q=\sum_i q_i`$. Each triple is in at most $`3Q`$ of these pair graphs. In each part of $`U_j`$ round $`r_j u_j`$ to its most frequent value by volume, one of $`0,\pm1`$. By the cut condition, the volume changed is at most twice the number of edges with unequal values divided by $`\eta`$, summed over that part: every nonchosen value occupies at most half. Multiply back by $`u_j`$, obtaining $`h_j\in K`$, and put $`h=\sum h_j`$. The supports before rounding are disjoint, but the errors can overlap; their multiplicity is at most Q. Thus

```math
 \Big\|\sum_j(r_j-h_j)\Big\|_2^2
    \le \frac{24Q^2}{\eta}
       \big(\theta+\delta(1+1/\alpha_i)\big)v=o(v/L^{10}).
```

The leftover of r has squared norm below $`v/L^{10}`$, proving (13) by the triangle inequality. Integrality, not a uniform support bound for the error, will let us use this same approximation for two different norms.

## 6. Producing an ordinary insertion

We prove that from any normal, fully split state there is an ordinary insertion. Together with finiteness in (10) this is a contradiction, since one can start at the empty state.

Let $`\Pi`$ be orthogonal projection onto $`H_0`$. By (12) choose x with

```math
 g_0=1_{\{x\}}/d_x,\qquad
 \|\Pi g_0\|_2^2\ge \dim(H_0)/M\ge c M^{-1/2}.
```

Indeed the sum of $`d_x\|\Pi(1_{\{x\}}/d_x)\|_2^2`$ is the dimension. For this x, $`cM^{-1/2}\le\|\Pi g_0\|_2^2\le\|g_0\|_2^2=1/d_x`$, so $`d_x\le C\sqrt M<s`$; also $`\|g_0\|_p,\|g_0\|_2\le1`$.

Use a truncation $`\mathcal T`$ keeping the longest prefix in decreasing order of absolute value whose volume is at most s (cutting off before the first overshoot). Then

```math
             \|h-\mathcal T h\|_2\le s^{1/2-1/p}\|h\|_p.
 \tag{14}
```

Indeed any discarded entry has absolute value at most $`s^{-1/p}\|h\|_p`$, even if the first discarded label has very large weight.

Starting at $`g_0`$, use up to $`N=\lfloor m^{a/1000}\rfloor`$ steps. Every current g has support of volume at most s. Put $`\beta=m^{-a/2000}`$.

* If $`\|Bg\|_2^2>\beta\|g\|_2^2`$, take $`\mathcal T(Ag)`$. By (4) squared 2-norm drops by a factor at most $`1-\beta/3`$, and by (5) p-norm grows by a factor at most $`1+C\delta^{1/11}`$, since input and output supports together have volume at most $`2s\le R`$.
* Otherwise, for nonzero g, select a threshold $`r=\sigma_u(g)`$ with volume v such that

```math
             \operatorname{cost}(r)\le\theta v,\qquad
             u^2 v\ge \|g\|_2^2/(20 L).
             \tag{15}
```

If it passes initial trimming we are done. If not, use h from (13) and take $`\mathcal T(g-u h)`$.

To justify (15), let $`G=\|g\|_2`$. Total integrated threshold volume under $`d(u^2)`$ is $`G^2`$. By (7) the portion violating the cost condition contributes at most $`C(\sqrt\beta+\sqrt\delta)G^2/\theta=o(G^2)`$. Thresholds below $`G/(2\sqrt M)`$ contribute at most $`G^2/4`$; none above G contribute. The integral of $`d(u^2)/u^2`$ over the remaining range is $`\log(4M)\le 4L`$, giving the other requirement.

We check the second step simultaneously for $`p'=2`$ and $`p'=p`$. Subtracting $`u r`$ lowers the $`p'`$-th power of the norm by at least $`u^{p'}v`$, by the threshold definition. Put $`e=r-h`$ and $`\lambda=2/L^{10}`$. Since e is integral, (13) gives

```math
          |\operatorname{supp} e|_d\le\lambda v,
          \qquad \|e\|_{p'}^{p'}\le\lambda v.
```

Adding $`u e`$ back costs in that power at most

```math
 \begin{split}
 C u^{p'}\lambda v
       + C u \sum_x d_x |e_x|\,|g_x|^{p'-1}
 &\le C u^{p'}\lambda v +
      C u (\lambda v)^{(3-p')/2}G^{p'-1}\\
 &=o(u^{p'}v),
 \end{split}
```

by Hölder and (15); we used $`|g_x-u r_x|\le |g_x|`$. Thus p-norm does not increase, and squared 2-norm decreases by at least $`G^2/(40 L)`$, before truncation.

Consequently p-norm stays below 2 for all N steps, since $`N\delta^{1/11}=o(1)`$. Immediately before any truncation it is below 4, also in the heat step by the unrestricted operator bound. Both untruncated steps preserve the projection onto $`H_0`$: $`A\Pi=\Pi A=\Pi`$, and $`h\in K`$. By (14) the total possible change to this projection has norm at most

```math
       4N s^{1/2-1/p}=o(M^{-1/4}),
```

as $`s=M m^{-1/4}`$, $`M\ge m`$, and $`1/p-1/2=9/22`$. In particular g stays nonzero. If no insertion occurred, squared 2-norm would be at most $`(1-\beta/3)^N=o(M^{-1/2})`$, contradicting the projection bound. This proves the assertion and (1) for fixed $`\epsilon`$.

## 7. Uniformity

For clarity, one can run the whole argument by contradiction on an original instance of size n with

```math
                   \epsilon=10^5\frac{\log\log\log n}{\log\log n},
              \qquad t_{\rm orig}>n^{1+2\epsilon}
```

for sufficiently large n. Use this fixed $`\epsilon`$ in choosing the densest subsystem. Its ratio is at least $`n^\epsilon`$, so $`n^\epsilon\le m\le n`$. All estimates remain valid: $`J=O(1/\epsilon)`$, and from (8)

```math
 \log(1/\kappa_0)
    =J\log(10^5/a)+\log(10^5/b_0^2)
       \le (0.021+o(1))\log\log n.
```

Thus $`\kappa_0\log m\ge(\log n)^{0.9}`$ eventually. All the powers saved, including in (9) and in the induction (10), absorb fixed powers of $`L,J,1/a,1/\kappa_0`$; (3) is uniform as well. This proves the stated quantitative version.
