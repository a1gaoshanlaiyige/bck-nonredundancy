# Two turns in a triangle complex

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

> **导读**　一个群要求的交换关系很多时，能把它画在多小的三角形复形上？单数可独立保留的三角形，还看不出交换关系的特殊性。改看实上同调的一次类和它们的杯积。沿一个三角形从一条边转到下一条边，一次转弯受顶点的链接图控制；连转两次，便同时看见一条边两端的链接。用两张链接公共部分无圈的性质，先挑出一批三角形，使两个端点上的四边形数不能同时太大。再切开链接中稀疏的割，把这个限制变成一次上同调维数的上界。所得自由阿贝尔群的顶点数下界，略去对数因子，指数为 $`7/8`$。

## 1. The bound

For a finite simplicial complex X let

```math
 t(X)=\dim_{\mathbb R}\operatorname{im}
 \big(\bigwedge\nolimits^2 H^1(X;\mathbb R)\xrightarrow{\ \smile\ } H^2(X;\mathbb R)\big).
```

We use the same notation for group cohomology. Let $`v(G)`$ be the least number of vertices in a connected simplicial complex with fundamental group G, for G finitely presented. Constants are absolute. Write $`L=\log(4n)`$ for a complex on n vertices, with natural logarithms unless indicated.

**Theorem.** For $`n\ge1`$,

```math
 t(X)\le C n^{16/7} L^{61}.
 \tag{1}
```

In particular

```math
 v(G)\ge c\, t(G)^{7/16}/\log^{27}(2+t(G)),\qquad
 v(\mathbb Z^r)\ge c\, r^{7/8}/\log^{27}(2+r)\quad(r\ge1).
 \tag{2}
```

Indeed, the classifying map of a connected complex X induces an isomorphism on first cohomology and an injection on second cohomology: one may make a classifying space by attaching cells of dimensions at least three. Thus $`t(X)=t(\pi_1 X)`$. Inverting (1) gives (2) (if $`n>t(G)`$ no inversion is needed), since the torus gives $`t(\mathbb Z^r)=\binom r2`$, and the case $`r=1`$ is immediate.

For the background see [Frick and Superdock, journal version, Theorem 1.1 and Question 1.2](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2), with exponents $`3/4`$ and 1. The explicit linear lower-bound conjecture appears in the [original preprint, p. 2](https://arxiv.org/pdf/2109.11952v1#page=2); the journal question asks about narrowing the gap. Compare also the proposed $`4/5`$ lower bound by [counting relations](vertex-numbers-and-counting-groups.md) and the proposed [sublinear upper bound](sublinear-abelian-vertex-numbers.md) $`C r/\sqrt{\log(2+r)}`$. The argument here is independent of both. It does not close the gap. It uses the real inner product in an essential step and does not give the same improvement for elementary abelian groups of fixed finite exponent.

## 2. Which triangles to keep

Fix a basis of first cohomology with real cocycle representatives and put their values on oriented edges into vectors $`v_{ij}=-v_{ji}`$. For any triangle ijk we have $`v_{ij}+v_{jk}+v_{ki}=0`$. Its row is

```math
                           v_{ij}\wedge v_{jk}.
```

The row is unchanged by cycling and reverses sign under a transposition. With vertices ordered, the columns of this matrix are the cup products of the representatives antisymmetrized without the factor $`1/2`$; they give twice the corresponding classes. Thus we can keep $`t=t(X)`$ triangles with independent rows. Discard all other faces of dimension at least two.

Two facts about these rows will suffice.

* For any two distinct vertices a and $`a'`$, their two link graphs intersect in a forest. Otherwise a simple cycle in the intersection suspends to a two-sphere of selected triangles. Every label is exact on that sphere, so each antisymmetrized cup product evaluates to zero on its fundamental cycle. This gives a nontrivial row dependence.
* Pass to any subfamily, even splitting vertices into several copies as long as each triangle lifts consistently and edges map injectively to old edges. Let the new complex, with no higher faces, have m edges, s triangles and first real Betti number b. Pulling back the labels still gives independent rows. Modulo two-coboundaries the column span has dimension at most $`\binom b2`$, and two-coboundaries have dimension at most m. Hence

```math
                            s\le m+\binom b2.
 \tag{3}
```

If $`t<100 n^2`$ there is nothing to prove. Color vertices independently and uniformly in three colors and retain rainbow triangles; fix a coloring retaining at least $`2t/9`$. Write A, B, C for the parts. Discard triangles at an edge whenever its current positive number of triangles is less than $`D=t/(100n^2)`$, until no such edge remains. Each edge is charged at most once, so we still have at least $`t/5`$ triangles. Record the edge degrees (numbers of triangles) at this time.

Bin these degrees into intervals $`[2^i D,2^{i+1}D)`$ for integers $`i\ge0`$, and keep the most frequent triple of bins, one for each edge type. The retained family has size at least $`ct/L^3`$. Let p, q, r be the **upper** endpoints for types AB, BC, CA respectively; these are fixed from now on. Each is between D and $`2n`$. If $`p_e`$ denotes the respective endpoint on an edge e, we have

```math
                 \sum_e p_e\le6t,
 \tag{4}
```

summing over edges of this family: each endpoint is at most twice the recorded degree. All subsequent degrees may decrease.

## 3. Comparing rectangles at two corners

In any current subfamily write s for its size, $`N(bc)`$ for the set of a with abc present, and $`n_{bc}=|N(bc)|`$, with analogous notation for the other types. Count rectangles in the link of b, rooted at the edge ac corresponding to $`T=abc`$:

```math
 R_{bcc'}=|N(bc)\cap N(bc')|,\qquad
 L_b(T)=\sum_{c'\in N(ab)}R_{bcc'}.
```

This counts ordered choices of $`a',c'`$ for which the rectangle on $`a,a';c,c'`$ is present, allowing coincident rows or columns. Equivalently one can sum over $`a'`$ first. In the link of c the corresponding quantities are

```math
 S_{bb'c}=|N(bc)\cap N(b'c)|,\qquad
 L_c(T)=\sum_{b'\in N(ac)} S_{bb'c}.
```

Define $`L_a(T)`$ cyclically. Write $`U_A,U_B,U_C`$ for any uniform upper bounds on these three counts; initially take $`pr,pq,qr`$. Put

```math
                 B_{BC}=q\big(pr+2q\max(p,r)\big)
```

and define the other two numbers by cyclic permutation. The key inequality is

```math
              \sum_T L_b(T)L_c(T)\le s\sqrt{U_B U_C B_{BC}} .
 \tag{5}
```

The same holds for the other two pairs, and for every further subfamily with the same upper bounds.

Indeed, put

```math
 E_{bc}=\sum_{b',c'} |N(bc)\cap N(bc')\cap N(b'c)|^2.
```

In expanding the sum of the products at bc, the triple intersection occurs to the first power multiplied by $`R_{bcc'} S_{bb'c}`$. Cauchy–Schwarz bounds this sum by

```math
 \sqrt{E_{bc}\sum_{c'}R_{bcc'}^2\sum_{b'} S_{bb'c}^2}
 \ \le\ n_{bc}\sqrt{E_{bc} U_B U_C},
```

since the first sum of squares of pair counts is exactly $`\sum_{a\in N(bc)}L_b(abc)`$ and the second has the analogous expression. Expand the square defining E in the other order. With $`G_{aa'}`$ the intersection of the links at a and $`a'`$, including the whole link when $`a=a'`$, one obtains

```math
 \sum_{bc}E_{bc}=\sum_{a,a'}\ \sum_{bc\in G_{aa'}}
                     \deg_{G_{aa'}}(b)\deg_{G_{aa'}}(c).
```

The diagonal costs at most $`pr\,s`$. Off diagonal the graph is a forest. Root each tree and charge each edge product to its child: the other degree is at most $`\max(p,r)`$, and the sum of child degrees is at most twice the number of edges. The total number of these edges with multiplicity is at most $`\sum n_{bc}^2\le q s`$. Thus $`\sum E_{bc}\le s B_{BC}/q`$; a second Cauchy–Schwarz over bc gives (5).

## 4. Selection and splitting

The point of selection is a uniform product bound $`U_B U_C=O(B_{BC})`$, and likewise in the other two directions. We cannot just impose this by Markov's inequality in (5), since its right hand side still involves the old bounds.

Set $`R=\max(1,\max_{ij}U_i U_j/B_{ij})`$, with the maximum over the three pairs. Initially $`R\le 2n`$, since for example $`(pq)(qr)/B_{BC}\le q`$. In one stage freeze U and R. Repeatedly remove a triangle satisfying all three inequalities

```math
                L_b(T)L_c(T)\le4\sqrt{U_B U_C B_{BC}},
 \tag{6}
```

and their cyclic versions, in the family **at removal**. Such a triangle exists while the family is nonempty by (5). Record a bit at each corner, for instance marking B just when $`L_b(T)\le U_B/R^{1/8}`$. Deplete the family, then take the largest of the eight bit classes. Put $`u_i=U_i/R^{1/8}`$ if marked in this class, and $`u_i=U_i`$ otherwise. For each pair

```math
                    u_B u_C/B_{BC}\le 4 R^{7/8}.
```

Indeed this holds at once with a marked endpoint; if neither is marked, (6) bounds $`U_B U_C`$ by $`4R^{1/4}\sqrt{U_B U_C B_{BC}}\le 4 R^{3/4}B_{BC}`$.

Within the retained class the mean of each rectangle count is at most $`4u_i`$. Charge each rooted rectangle to its earliest removed triangle, which then still saw the whole rectangle. Moving the root to that triangle has at most four choices of original position, also for degenerate rectangles. Discard triangles whose counts in this class exceed $`24u_i`$ in any direction, losing at most half. Counts only go down, so with the new $`U_i=24u_i`$ this stage retains at least $`1/16`$ of the family and gives $`R_{\rm new}\le2304 R^{7/8}`$. After $`\lceil\log L/\log(8/7)\rceil`$ stages we have

```math
 U_i U_j\le C B_{ij},\qquad
 s_0\ge c t/L^{24},
 \tag{7}
```

where $`s_0`$ is the size now; indeed $`3+\log(16)/\log(8/7)<24`$. No current lower bound on edge degrees was required during these stages.

We refine once more to obtain expansion. Let

```math
                 \zeta=s_0/(100t),\qquad \eta=1/(100\log_2(4n)).
```

Apply the following operations as long as possible, always dropping unused edges and isolated vertices.

1. Discard all triangles at any edge of positive degree less than $`\zeta p_e`$.
2. If in some vertex link a nontrivial cut has fewer crossing edges than $`\eta`$ times the smaller volume (sum of link degrees), discard the crossing triangles and split the vertex in two according to the cut. Each edge at that vertex is assigned to its own side. Every remaining triangle lifts consistently.

Every old edge has at most one copy, and every nonempty cut side retains internal edges. There are only finitely many operations, since between deletions each split increases the number of vertices, at most twice the original edge count. Rule 1 costs at most $`6\zeta t`$ by (4). Charge rule 2 to incidences on the smaller side in that link, at most $`\eta`$ per incidence. A given triangle is charged at most twice per split at its corner. If charged and retained there, the new link volume at that copy is at most half of the previous volume. Changes at other vertices only rename link vertices or delete edges. Thus the total cost is at most $`6\eta\log_2(2n^2)s_0`$ since the original link volumes are at most $`2n^2`$, and a last charge can include the deletion. We retain $`s\ge s_0/2`$ triangles.

In this final complex all positive edge degrees $`d_e`$ satisfy $`d_e\ge\zeta p_e`$, and every link has conductance at least $`\eta`$. The rectangle bounds of (7) are preserved: any rectangle in a new link projects to a rectangle in an old link, injectively for fixed root by edge injectivity. We keep the tripartite notation for vertex copies.

## 5. Going around twice

Orient all edges cyclically $`A\to B\to C\to A`$. On functions on these edges take the real inner product with weights $`d_e`$. Define the turn P by

```math
              (Pf)_{ab}=d_{ab}^{-1}\sum_{c\in N(ab)} f_{bc}
```

and cyclically. The adjoint turns the other way. Write $`\|M\|_4^4=\operatorname{tr}((M^*M)^2)`$ for the fourth power of the Schatten 4-norm. We claim

```math
                     \|P^2\|_4^4\le C\zeta^{-8}s/D^4 .
 \tag{8}
```

In orthonormal coordinates the block of $`P^2`$ from CA to AB has entry at row ab, column $`ca'`$ equal to

```math
                 \frac{1}{\sqrt{d_{ab}d_{ca'}}\,d_{bc}}
```

if abc and $`a'bc`$ are present, zero otherwise. In the fourth trace expansion, fix the B endpoints $`b,b'`$ of the two rows and the C endpoints $`c,c'`$ of the two columns. The number of choices of the four remaining endpoints is

```math
                  R_{bcc'} R_{b'cc'} S_{bb'c} S_{bb'c'} .
```

They are independent choices, with repeats permitted. Summed over $`b,b',c,c'`$, this product is bounded by the sum of $`R_{bcc'}^2 S_{bb'c}^2`$, by pairing opposite corners and using the arithmetic–geometric mean inequality. The latter sum is at most

```math
 \sum_{bc} n_{bc}^2 U_B U_C\le C q s B_{BC}.
```

The weight of any term is at most $`\zeta^{-8}/(p^2r^2q^4)`$. Finally

```math
 \frac{B_{BC}}{p^2r^2q^3}
     =\frac{1}{prq^2}+\frac{2\max(p,r)}{p^2r^2q}\le\frac{3}{D^4}.
```

The other two blocks have the same estimate; their domain and range summands are disjoint, proving (8).

Next, write $`I_{\rm in}`$ and $`I_{\rm out}`$ for orthogonal projections onto functions constant on edges entering, respectively leaving, each vertex (one constant per vertex). At vertex b, P is the link averaging operator from outgoing to incoming edges. It carries the outgoing constants to incoming constants with the same values and norms; $`P^*`$ does the reverse. On the orthogonal complements these operators have norm at most $`1-\epsilon`$, where $`\epsilon=\eta^2/2`$.

For completeness, in any of these bipartite links, with undirected edge set E, a nonnegative function h supported on volume at most half satisfies

```math
 \eta \sum_x \deg(x) h_x^2
 \le \sum_{xy\in E}|h_x^2-h_y^2|
 \le \Big(\sum_{xy\in E}(h_x-h_y)^2\Big)^{1/2}
                   \Big(2\sum_x\deg(x)h_x^2\Big)^{1/2}.
```

The first inequality integrates cuts of $`h^2`$. For mean-zero g apply the result to the positive and negative parts after subtracting a weighted median; their energies sum to at most the energy of g and the squared norms sum to at least its squared norm. Hence the full link walk on mean-zero functions has Rayleigh quotient at most $`1-\epsilon`$. Its block form has the two averaging maps off diagonal and zero diagonal. On the space with mean zero separately on both sides its largest eigenvalue is the one-way norm on those complements, giving the assertion.

## 6. What a harmonic cochain sees

Represent first cohomology by closed cochains orthogonal to all gradients in the weighted inner product. For such f the triangle equations averaged at each edge give

```math
                 f+Pf+P^*f=0.
 \tag{9}
```

Orthogonality says that the mean on incoming edges at each vertex equals the mean on outgoing edges there: both total weights are the number of incident triangles. Denote the common norm of the two constant projections by M. Apply P to (9) and project to incoming constants. Both $`Pf`$ and $`PP^* f`$ give $`I_{\rm in}f`$ under that projection. Consequently $`2M\le\|P^2f\|`$. Using the link estimate on $`P^*f`$ after removing its outgoing constant part gives

```math
 \|Pf\|\le\|P^2f\|+\|PP^* f\|
     \le \tfrac32\|P^2f\|+(1-\epsilon)\|P^*f\|.
```

Add the reverse inequality with P and $`P^*`$ interchanged. By (9),

```math
             \epsilon\|f\|\le\tfrac32\big(\|P^2 f\|+\|(P^*)^2 f\|\big).
```

For a unit vector $`f`$, $`\|Mf\|^4\le\|M^*Mf\|^2`$ for any operator M. Thus summing fourth powers on an orthonormal basis of the b-dimensional harmonic space gives

```math
            b\epsilon^4\le81\|P^2\|_4^4.
```

This is why the fourth trace of a **two-turn** block, rather than the spectrum of an individual link, controls the number of independent classes.

Combining (7) and (8) with $`\epsilon^{-4}=O(L^8)`$, $`\zeta^{-8}=O(L^{192})`$, and $`s\le t`$, gives $`b\le C t L^{200}/D^4`$. Edge injectivity gives $`m\le n^2`$. Applying (3) to this very complex,

```math
                  c t/L^{24}\le n^2+C t^2 L^{400}/D^8.
```

Either $`t\le C n^2 L^{24}`$ or, substituting $`D=t/(100n^2)`$, $`t^7\le C n^{16} L^{424}`$. Both imply (1).
