# Triangular relations, vertex numbers and the count of fundamental groups

*Research manuscript, 12 December 2026. Proposed proofs, not externally refereed. No priority claim is made.*

> **导读**　一个三角球面总有一片三角形可删：它的边界能沿着其余部分缩成一点，基本群不变。对点数最省的表示反复这样做，便能改善自由阿贝尔群的顶点数下界，也能处理所有有限指数。反过来，如何保证许多不同的三角形列表真的给出许多不同的群？我们给每个顶点装上一个固定的三阶对称群，沿每条边加交换关系。这样从抽象群的有限子群就能读回三角形，若原群有扭，只需再给一个二值特征。整个标记过程只把顶点数放大常数倍。

## 1. Statements

Let $`v(G)`$ be the minimum number of vertices of a connected simplicial complex with fundamental group G. We work with finitely presented groups. Only the two-skeleton is needed. This is the Karoubi–Weibel complexity of G by [Babenko–Moulla, Theorem 1.2](https://arxiv.org/pdf/2111.00852#page=2). Use $`b_i(G;F)`$ for the dimensions of group homology with trivial coefficients in a field F. Write $`R(G)`$ for the minimum number of relators over finite presentations and $`\mathrm{def}(G)`$ for the maximum of generators minus relators. All unspecified constants below are absolute.

**Theorem 1.** If $`v(G)\le n`$ with $`n\ge3`$, there is a presentation with $`\binom{n-1}2`$ generators and at most

```math
 B(n)=\frac{\binom n2}{6}\left(1+\sqrt{8n-23}\right)                 \tag{1}
```

relators. In particular $`b_2(G;F)\le R(G)\le B(n)`$ and

```math
 b_2(G;F)-b_1(G;F)\le-\mathrm{def}(G)
         \le B(n)-\binom{n-1}2 .
```

The exponent $`5/2`$ in each of these upper bounds is best possible, even on torsion-free groups admitting a finite two-dimensional classifying space.

For an abelian group $`G=\mathbb Z^r\oplus T`$ with T finite, let a be its minimum number of generators. Then

```math
 c\left(a^{4/5}+\sqrt{\log |T|}\right)
 \le v(G)\le C\left(1+a+\sqrt{\log |T|}\right).                       \tag{2}
```

In particular $`c a^{4/5}\le v(\mathbb Z^a)\le C a`$ for $`a\ge1`$, and the same bounds, with upper constant allowed to depend on k, hold for $`(\mathbb Z/k)^a`$ for **every** $`k\ge2`$. This improves the exponent $`3/4`$ in [Frick and Superdock, Theorem 1.1](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2) and answers their question about powers of finite cyclic groups affirmatively ([2025 journal version, Question 1.3](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2); [arXiv v1, Question 1.2](https://arxiv.org/pdf/2109.11952v1#page=2)). This is distinct from the question of closing the gap for free abelian groups ([journal version, Question 1.2](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2)), which remains open here.

**Theorem 2.** Let $`N(n)`$ count isomorphism types of groups with $`v(G)\le n`$. For sufficiently large n,

```math
             c n^{5/2}\le\log N(n)\le C n^{5/2}\log n .               \tag{3}
```

In particular $`\lim_{n\to\infty}\log\log N(n)/\log n=5/2`$. The two self-contained bounds in (3) differ by a logarithm. The companion triangle-closure result, via Theorem 3 below, sharpens the lower bound to match the upper one. Compare the elementary enumeration in [Babenko–Moulla, Corollary 1.3](https://arxiv.org/pdf/2111.00852#page=3) for groups of free index zero.

## 2. Deleting spherical relations

Start with a connected two-skeleton. We can add leaf edges up to n vertices, then complete its graph without changing the homotopy type. Whenever there is a path of length two with nonadjacent endpoints, add their edge and the triangle on the path. This is an elementary expansion. Iterate until the graph is complete.

Delete triangles as long as a triangle has boundary nullhomotopic in the complex without its interior. Such a deletion preserves the fundamental group by van Kampen. In particular there remains no triangulated two-sphere as a subcomplex, since its complement of an open face would supply a disc. This argument concerns the fundamental group only; it need not preserve second homology of the space.

We recall the common-link proof of [T. Sós–Erdős–Brown, Theorem 3, pp. 223–224](https://renyi.hu/~sos/1973_On_The_Existence_of_Triangulated_Spheres_in_3_Graphs_and_Related_Problems.pdf#page=3) to keep the constants explicit. Let t be the number of remaining triangles, $`m=\binom n2`$, and $`d_e`$ the number on edge e. For any two vertices u and v the intersection of their link graphs is a forest on at most $`n-2`$ vertices. A cycle would give its suspension with apices u and v, a triangulated sphere; other edges and triangles can be ignored. Therefore

```math
 \tfrac12\left(9t^2/m-3t\right)\le
 \sum_e\binom{d_e}2
 = \sum_{u<v}|E(\operatorname{lk}u\cap\operatorname{lk}v)|
 \le m(n-3).
```

This gives (1). Collapsing a spanning tree now gives the asserted presentation. For the bound (1) it would suffice to find and delete a face of any such suspension repeatedly, a polynomial time operation not requiring a solution to a word problem.

Any presentation with g generators and t relators gives a two-complex Y with $`b_1(Y;F)=b_1(G;F)`$ and $`b_2(Y;F)=t-g+b_1(G;F)\le t`$. A classifying space can be built from Y by adding cells of dimension at least three, so the map from its second homology to group homology is onto. This proves the two estimates. Since a choice of at most $`B(n)`$ triangles in a complete graph suffices to present every group in question, counting these choices gives the upper bound in (3).

For the abelian claim take a prime p realizing $`a=\dim_{\mathbb F_p}H_1(G;\mathbb F_p)`$, using the invariant factors of T, and use the field Künneth formula on the product of the cyclic and infinite cyclic factors. This gives $`b_2(G;\mathbb F_p)\ge\binom a2`$, with one more dimension for every finite cyclic factor of order divisible by p. This yields the first term in (2). For the other term, the first homology torsion order of a complex on n vertices is at most $`3^{\binom n2/2}`$: it is the torsion order of the cokernel of its triangular boundary matrix, so apply Smith normal form and Hadamard's bound to a full-rank minor. For the upper bound use the a generators, all pairwise commutators, and binary powering to impose each order. This takes total expanded size $`O(1+a^2+\log|T|)`$; the compression in §4 below gives (2). See also [Prescribed hypertrees, §§2–6](prescribed-hypertrees.md) for the homotopy version and the cyclic case.

## 3. Many triangles with no hidden triangular relations

Here is a convenient variant of the projective-plane construction of [T. Sós–Erdős–Brown, p. 224](https://renyi.hu/~sos/1973_On_The_Existence_of_Triangulated_Spheres_in_3_Graphs_and_Related_Problems.pdf#page=4). Let q be a power of three. Take three parts, each a copy of $`V=\mathbb F_q^2`$. Use the complete graph on their union and allow triangles with one vertex from each part, with labels satisfying

```math
              x+y+z\in D,\qquad D=\{(t,t^2):t\in\mathbb F_q\}.          \tag{4}
```

There are $`q^5`$ such triangles. Keep an arbitrary subset, obtaining a complex X. Every vertex link, apart from isolated vertices, is bipartite and has no four-cycle. Indeed a nonzero difference of elements of D has a unique ordered representation if it has one at all: its coordinates give the difference of the two parameters and then their sum. A rectangle in a link gives two different such representations of the same nonzero difference.

Give all edges length one and each triangle its equilateral metric. Each injective link loop has length at least $`2\pi`$, since link edges have length $`\pi/3`$. By the link condition and Cartan–Hadamard theorem, the universal cover $`\widetilde X`$ is a complete CAT(0) space. We use here [Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, II.4–5](https://doi.org/10.1007/978-3-662-12494-9); the complexes are locally finite with only finitely many shapes. The same conclusion for a graph uses its universal covering tree. In particular:

* X is aspherical and its group G is torsion-free. A finite group of deck transformations fixes the unique circumcentre of a finite orbit, so must be trivial.
* Every three pairwise adjacent vertices of $`\widetilde X`$ bound a triangle there. The three edges are geodesics, since they are local geodesics. Their comparison angles are $`\pi/3`$, so the angle at each vertex is at most $`\pi/3`$. Two distinct incident edge directions have this property only if joined by a link edge, which gives the face.
* No clique has size four, as it would give a triangle in a vertex link. Thus the cliques of the covering graph are exactly the simplices of $`\widetilde X`$.

Taking all $`q^5`$ triangles, $`b_2(G;F)\ge q^5-\binom{3q^2}2`$ for every field by the cellular chain complex; $`b_1(G;F)=O(q^4)`$. Together with §2 this gives the sharpness assertions of Theorem 1. Powers of three suffice to keep $`3q^2`$ within a fixed factor of any sufficiently large vertex budget.

Different subsets of the triangles in (4) need not a priori have different fundamental groups. The rest of the proof of Theorem 2 addresses exactly this distinction.

## 4. A relative compression lemma

This is a relative version of the compression in [Prescribed hypertrees](prescribed-hypertrees.md). We need the option of using a dense old complex without charging for the length of its old list of relations.

**Lemma.** Start with a connected complex on b vertices, presented by collapsing a spanning tree in the usual way. Add generators and relations of total expanded size

```math
 s=1+\#\{\text{new generators}\}+\sum_{\text{new relators }w}(1+|w|).
```

Suppose each old generator occurs at most L times among the **new** relators, counting either sign. Then the new group has vertex number at most $`C_L(b+\sqrt s)`$. There is no size or occurrence bound on the old relators.

**Proof.** Omit empty new relators. By introducing generators for partial products of long words, reduce the new relations to length at most three, increasing s by at most an absolute factor and preserving the old occurrence counts in them. Replace each new generator used many times by one copy per occurrence, equated along a chain. Each of the resulting new generators occurs at most three times, and s is still within a constant factor of its original value. Unused new generators are retained.

Build a formal graph with some of its edges marked, and a list of triangular faces in it. In its presentation an oriented edge is a letter (the reverse is its inverse), an unmarked edge is the identity and each triangle gives the word around it. Keep the entire old graph as anchors, mark its non-tree edges and keep all old triangles. Give each new generator a private marked edge with two new endpoints.

For each occurrence of an oriented letter ab in a new relation, introduce two fresh vertices p and q and the triangles abp and bpq. Mark bp and pq but not ap or bq. The equations then read $`ab\cdot bp=1`$ and $`bp\cdot pq=1`$, so the oriented edge pq is a private copy of the letter ab. For a relation of length $`j\in\{2,3\}`$, form a polygon on these copies in order,

```math
               p_1q_1p_2q_2\cdots p_jq_j,
```

with unmarked connecting edges, and cone it from a fresh vertex. Mark all spokes except one. The face equations successively eliminate the marked spokes, beginning at the unmarked spoke, and impose just the boundary word. For a relation of length one use a single triangle on pq and a fresh point, with both other edges unmarked. Thus the formal presentation is correct. All edge uses just specified are consistent by privacy of the vertices chosen for each occurrence and each cone.

The graph has $`O(s)`$ nonanchor vertices, each of bounded degree. Every anchor has degree $`O_L(b)`$ by the occurrence bound on each of its old incident edges. Give all anchors different labels, reserved for them. Greedily assign the other vertices labels from a second alphabet of $`C'_L M`$ symbols, where $`M=b+\lceil\sqrt s\rceil`$. Require different labels within graph distance two and distinct unordered label pairs on all edges. Enforce a capacity of M vertices per new symbol. When assigning a vertex:

* There are $`O(M)`$ full symbols, and at most $`O_L(M)`$ labels within distance two.
* Each already labelled neighbour has a symbol incident to at most $`O_L(M)`$ completed edge pairs: it is either a single anchor or at most M bounded-degree vertices. Forbid its previous partners. The number of neighbours here is bounded since the vertex being assigned is not an anchor.

The newly completed edges have distinct pairs among themselves by the distance-two rule. A large enough $`C'_L`$ therefore works. Compression preserves the formal presentation: edges inject and distinct formal triangles cannot have equal image, since they would share all three edges.

Take the complete graph on the labels, add an apex adjacent to every label, and use the listed triangles together with the cones from that apex on every pair except the marked pairs. Contract the apex star. The cone equations kill exactly the unmarked pairs, including the unused ones, leaving the formal presentation. This proves the lemma. The absolute case takes one anchor and no old edges. $`\square`$

## 5. Reading the lifted cliques from finite subgroups

Let X be any connected finite simplicial complex on b vertices with group G. Let $`\Lambda`$ be the one-skeleton of its universal cover, with G acting by deck transformations. Form the graph product P of one copy $`A_w`$ of the symmetric group $`S_3`$ for each vertex w of $`\Lambda`$. Thus take their free product and impose commutation between any two factors on adjacent vertices. Define

```math
           \Gamma_X=P\rtimes G,\qquad
           \chi:\Gamma_X\longrightarrow\mathbb Z/2                       \tag{5}
```

by permuting the factors via deck transformations, and taking the sum of the sign characters on the factors and zero on G. A clique has at most b vertices and contains no two vertices in the same G-orbit, since no edge covers a loop.

**Cost.** One has $`v(\Gamma_X)\le Cb`$. In the presentation of G choose lifts of the vertices along a spanning tree. Let $`g_{uv}`$ carry the chosen lift of v to the endpoint of the lift of the edge uv from the chosen lift of u. With the corresponding convention for deck action, this is the old edge letter, or 1 for tree edges. Take a fixed finite presentation of $`S_3`$ at each chosen lift. For one orientation of every old edge impose

```math
                  [A_u,g_{uv} A_v g_{uv}^{-1}]=1                       \tag{6}
```

on all pairs from the fixed generating sets. This presents (5): every factor at a lift of u can be sent back to the corresponding conjugate of $`A_u`$ in the displayed presentation, since lifts are simply transitive under G within each fibre. Every commuting relation is a translate of (6); the resulting map of P is G-equivariant and gives the inverse. There are $`O(b^2)`$ new letters and relations in total expanded size, with uniformly bounded occurrences of each old letter in them. Apply §4.

**Finite subgroups of P.** For a clique C let $`P_C=\prod_{w\in C} A_w`$. This product embeds by retraction killing all other factors. More generally the graph product of any induced subgraph embeds the same way. Every finite subgroup of P is P-conjugate into a clique product. Indeed, every element uses finitely many factors so we may argue for a finite induced subgraph W by induction. At a vertex w its graph product splits as

```math
 P_W=P_{W-\{w\}}*_{P_{\operatorname{lk}w}}
                 (P_{\operatorname{lk}w}\times A_w)
```

directly from the presentation. A finite subgroup fixes a vertex of the amalgam tree: take the centre of the finite subtree spanned by an orbit and use absence of inversions if the centre is an edge. Hence it conjugates into a displayed factor. In the second factor project to the link and use induction there. This proves the assertion, including the cases of the empty and complete graphs.

For a subgroup B of P record the vertices w on which its coordinate retraction $`P\to A_w`$ is nontrivial. This support is invariant under P-conjugacy, and G translates it in the indicated way. A nontrivial finite B has nonempty support contained in a clique, by the previous paragraph. The support of $`P_C`$ is C itself. In particular $`P_C`$ for a maximal clique C is maximal among finite subgroups of P: an inclusion in a conjugate clique product forces inclusion of supports, then equality of orders.

**Excluding spurious torsion.** A finite subgroup B of $`\Gamma_X`$ with nontrivial projection H to G has trivial intersection with P. Otherwise the support of $`B\cap P`$ would be a nonempty H-invariant clique, impossible because deck transformations act freely on vertices and a clique meets each orbit at most once.

In this case $`\chi(B)=0`$. Indeed, an element $`(a,g)`$ of B has the order d of g. Write $`\bar a`$ for its finitely supported vector of signs over $`\mathbb F_2`$, indexed by the vertices of $`\Lambda`$. Taking its d-th power gives

```math
                       \sum_{i=0}^{d-1}g^i\bar a=0.
```

Every orbit of $`\langle g\rangle`$ on vertices has length d. Thus the sum of the entries on each orbit is zero, and so is the full sum.

**Recovery.** It follows that the maximal finite subgroups of $`\Gamma_X`$ on which $`\chi`$ is nontrivial are exactly the conjugates of the maximal clique products. Inside such a product the minimal nontrivial normal subgroups are precisely the alternating groups $`A_3`$ in the separate coordinates. Indeed any nonidentity element has a noncentral coordinate, so taking commutators with that coordinate gives a nontrivial subgroup there in the intersection with a normal subgroup containing the element. The unique minimal nontrivial normal subgroup of $`S_3`$ is $`A_3`$.

Take as abstract vertices the $`\Gamma_X`$-conjugacy classes of these minimal normal subgroups, ranging over the indicated maximal finite groups. They are exactly the vertices of X: P-conjugation preserves singleton support and the G-action identifies precisely the lifts of the same vertex. Use as faces all subsets of the classes obtained from a single maximal finite group. This recovers **exactly** the projected cliques of $`\Lambda`$, because each clique extends to a maximal one. When G is torsion-free all finite subgroups already lie in P, and no character is needed for the reconstruction.

## 6. Counting and the triangle closure problem

On the complete graph with labelled vertices $`1,\ldots,n`$, call a list of triangles **closed** if every triangular edge loop that is nullhomotopic in the corresponding complex is already in the list. Equivalently, start with any list and add all its nullhomotopic triangles. This operation does not change the fundamental group or which loops in the graph are trivial, so yields a closed list. Denote the number of such lists by $`C(n)`$.

**Theorem 3.** For an absolute constant D and all $`n\ge1`$,

```math
             N(n)\ \le\ C(n)\
             \le\ n!\,2^{\binom{\lceil Dn\rceil}2}\,
                           N(\lceil Dn\rceil).                           \tag{7}
```

The first inequality follows by completing the graph as in §2 and taking closure. For the second, apply (5) to each closed list. A triangle loop lifts closed in the universal cover if and only if it is nullhomotopic, and this is precisely the condition for its vertices to be the projections of a clique of size three. Hence §5 recovers the closed list up to relabelling from the group with its character. Its vertex number is at most $`\lceil Dn\rceil`$, so it admits a generating set of size at most $`\binom{\lceil Dn\rceil}2`$, bounding the number of choices of character by the power of two in (7). At most $`n!`$ labellings remain. This proves (7), without any restriction on torsion.

In §3 each independently chosen list was already closed, and the original groups were torsion-free. In fact for $`b=3q^2`$ even without counting characters we have

```math
                 b!\,N(\lceil Db\rceil)\ \ge\ 2^{q^5}.
```

Taking the largest power of three fitting the budget gives the lower bound in (3) and completes the independent proof of Theorem 2.

**Sharper count using the companion result.** Theorem 1 of [Triangle closure entropy](triangle-closure-entropy.md) gives at least $`\exp(c n^{5/2}\log n)`$ closed lists on the labelled complete graph for all sufficiently large n. By (7), the costs of characters and labellings are lower order in the logarithm. Applying the result with $`n=\lfloor (m-1)/D\rfloor`$, and using §2 for the upper bound, gives

```math
                    \log N(m)=\Theta(m^{5/2}\log m).
```

Only this final sharpening uses the companion counting theorem.
