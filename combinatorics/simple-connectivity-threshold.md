# Simple connectivity in the Linial–Meshulam model: a lower bound at the triangulation constant

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

**中文导读。** 在完全图的每个三角形上独立地以概率 $p$ 贴一张面。什么时候每个圈都能缩成一点？Luria 和 Peled 证明，只要 $p$ 略大于 $\sqrt{27/(256n)}$，每个三角圈都能找到一张嵌入的三角剖分圆盘。他们猜想，允许填充盘折回来、重复使用同一面，也不能把阈值降低一个固定比例。本文给出该猜想的一个证明方案。核心分两步：切开少数分叉边，保留 Tutte 的平面计数常数；再对各面的出现次数取一个略小于一次的幂，把分叉处的误差吸收掉。临界密度的小闭曲面不能一概当作罕见事件删掉。我们保留它们，在辅助空间中额外准许其上的圈收缩，证明即使这样仍有大量圈不能收缩。我们还给出两级计数：能缩的三角圈有 $n^{5/2}$ 量级，其中能缩却不围出嵌入盘的恰有 $n^{3/2}$ 量级。第二级主项的形状是把盘中两个顶点粘成一个点。

## 1. Statement and plan

Let $Y=Y_2(n,p)$ have complete graph on $[n]$ as 1-skeleton and each of its possible triangles independently with probability $p$. Put
$$
 \Gamma=\frac{256}{27},\qquad \lambda=\sqrt\Gamma,\qquad c_*=\lambda^{-1}.
$$
A triangular loop uses three distinct vertices, and is counted without a starting point or orientation. Write $C(Y)$ for the number of these loops that are null-homotopic. Write $D(Y)$ for the number that bound **embedded** triangulated discs in $Y$, counting the one-face disc as well.

We will use the following countable family $\mathcal P$. Start with a triangulated disc with triangular boundary and at least one interior vertex. Identify two vertices, keeping the three boundary vertices distinct. Require the resulting complex to have the same number of triangles (none degenerates and no two coincide), and the number of edges to decrease by at most one. Retain the boundary triangle as a marked **circuit**. Use isomorphism classes of the resulting marked complexes, not pairs of vertices or parametrizations of the disc. For $P\in\mathcal P$ write $f(P)$ for the face count and $\operatorname{Aut}_\partial(P)$ for the automorphism group preserving the marked circuit setwise.

**Theorem 1.** For every fixed $0<c<c_*$, at $p=c/\sqrt n$ one has
$$
 \begin{split}
 n^{-3/2}(C(Y)-D(Y))&\ \xrightarrow{\ \mathbb P\ }\
       \sum_{P\in\mathcal P}\frac{c^{f(P)}}{|\operatorname{Aut}_\partial(P)|},\\
 n^{-5/2} C(Y)&\ \xrightarrow{\ \mathbb P\ }\
       \frac{c}{6}\sum_{k\ge0}\frac{6(4k+1)!}{k!(3k+3)!}\,c^{2k}. \tag{1}
 \end{split}
$$
Both limits are finite and strictly positive. In particular $Y$ is not simply connected with probability tending to one. With [Luria–Peled, Theorem 1.1](https://arxiv.org/pdf/1806.03351#page=2) for $c>c_*$, this gives the sharp threshold $c_*/\sqrt n$ of their **Conjecture 1.3**. No assertion is made about the limiting probability at equality. The fixed-factor statements give the vanishing-relative-error convention of that paper by monotonicity and diagonalization.

The proof does not assume that a minimal filling is embedded. It counts distinct faces first, using Tutte's enumeration up to a controlled cost for topological complexity. We select a small part of a diagram image by a variational rule and estimate multiplicities outside that part. The small exceptional part is handled by elementary surface topology. The passage from local to global filling estimates uses [Babson–Hoffman–Kahle, Theorem 3.11](https://arxiv.org/pdf/0711.2704#page=7), abbreviated [BHK]. The appendix also gives a direct argument for this passage in the range needed here. The method is related to their use of multiplicity levels and to the minimal-cycle approach of [Costa–Farber, Definitions 19–20 and Lemmas 23–27](https://arxiv.org/abs/1509.04837); our deterministic arguments below only require the explicitly stated estimates on small subcomplexes. A coarser counting argument allowing deletion of nonredundant relations would not suffice here.

For clarity, $O_{\mathbb P}$ denotes boundedness in probability after division by the displayed scale. All constants below may depend on $c$. Homology in the proof of the lower bound is over $\mathbb Q$ unless another field is specified.

## 2. Counting shapes at the planar exponential rate

A pure complex here is the union of a nonempty set of triangular faces and their subfaces. Call it **strong** if its faces are connected by edge adjacency. Strong components have disjoint edge sets but can meet at vertices. Use $v,e,f$ for the numbers of vertices, edges and faces. At an edge $a$ let $d_a$ denote the number of incident faces. Put
$$
 l=\#\{a:d_a=1\},\qquad B=\sum_a(d_a-2)_+,\qquad
 L=2e-3f=l-B.
$$
Thus with $\chi=v-e+f$ one has
$$
                        v-f/2=\chi+L/2.                       \tag{2}
$$

**Lemma 2.** For every $\epsilon>0$ the number of unlabelled strong simplicial complexes with fixed $f,l,B,\chi$ is at most
$$
 \lambda^f\exp\!\left(\epsilon f+
 C_\epsilon(1+l+B+(-\chi)_+)\log^6(f+2)\right).             \tag{3}
$$

**Proof.** Write $J=1+l+B+(-\chi)_+$. First keep only the gluings across edges of degree two and split all vertices into the fans given by their links. This produces compact triangulated surfaces, not necessarily orientable, with boundary sides numbering at most
$$
         l+\sum_{d_a\ge3}d_a\le l+3B.
$$
In this step one can have parallel boundary edges. The links of vertices after splitting are intervals or circles. Every component has boundary unless it is the entire face set, by strong connectivity. There are $O(J)$ components. If $b\le3B$ edges and $a$ vertices were added, the sum of their Euler characteristics is $\chi+a-b$. It follows, using the upper bound two per connected surface, that $a=O(J)$ and that the sum of the Euler genera after capping boundary circles is $O(J)$. By Euler genus we mean $2-\chi$ on each closed surface.

We next cut these surfaces into pieces of at most
$$
                  m=\left\lceil\log^4(f+2)\right\rceil
$$
triangles. The number $K$ of additional paired edges cut can be taken to satisfy
$$
       K=O\big(f/\sqrt m+\sqrt{J f}\log(f+2)\big).             \tag{4}
$$
Indeed, for a component of $s>m$ triangles and capped Euler genus $g$, apply an embedded-graph separator to its triangle dual graph. One may use [Dujmović–Morin–Wood, Theorem 14 and Lemma 1](https://arxiv.org/pdf/1306.1595#page=14), giving $O(\sqrt{(1+g)s})$ separator vertices, with remaining components of size at most $2s/3$. Parallel edges can be ignored in finding the separator. Cut the edges incident to the separator triangles, keeping those triangles individually, and separate vertex fans anew. The dual has degree at most three, so the same bound holds for the cut cost. At every depth the capped genera sum to $O(J)$: the pieces are subsurfaces with disjoint interiors, after slight trimming near shared edges and vertices. For disjoint subsurfaces of a connected closed surface this inequality follows by adding Euler characteristics of the pieces and their complement, since the adjacency graph of the gluing along boundary circles is connected. Equivalently take disjoint regular neighbourhoods of the component dual graphs, with their induced bands. The sum of the $\sqrt s$ terms is $O(f/\sqrt m)$ by charging $1/\sqrt s$ per triangle along a geometrically shrinking chain. The sum of $\sqrt{gs}$ at each depth is $O(\sqrt{Jf})$ by Cauchy–Schwarz; the depth is $O(\log(f+2))$. This proves (4).

There are now $O(J+K)$ pieces, total boundary length $O(J+K)$, and at most $O(J)$ pieces with positive genus. Describe the positive-genus pieces crudely by specifying all triangle gluings, at cost $O(Jm\log(f+2))$ bits. For each genus-zero piece subdivide its boundary edges and cap all boundary circles to obtain a **simplicial** sphere with at most a constant times its boundary length in extra faces. Here are details ensuring that the enumeration for simple triangulations applies. Distinct parallel edges before subdivision can only have come from copies of a single original edge, all of them on the boundary. There are no loops. Subdivide each boundary edge once using a private midpoint, and retriangulate each affected triangle by coning its new polygonal boundary to a private centre. Cone each subdivided boundary circle to a distinct new vertex. The resulting graph is simple and the faces are distinct; any remaining original triangles already had distinct original vertex triples.

The number of unlabelled simplicial spheres with $s$ triangles is at most $C\lambda^s$. To see this remove one distinguished face, fix its three vertices in order, and use Tutte's count in [Luria–Peled, Theorem 2.1](https://arxiv.org/pdf/1806.03351#page=3):
$$
 t_k=\frac{6(4k+1)!}{(3k+3)!},\qquad
 t_k/k!=O\big(\Gamma^k/(k+1)^{5/2}\big).
$$
Here $s=2k+2$ and $t_k$ counts discs with the $k$ internal vertices labelled. Fixing the outer triangle pointwise leaves no nontrivial automorphism by propagation across edges, so division by $k!$ is valid.

All ancillary choices, including the ordered list of sizes, markings to undo the caps and subdivisions, regluing the cut sides and restoring the split vertices, use $O((J+K)\log(f+2))$ bits beyond the crude cost for the positive-genus pieces. For instance each cut or undoing of a fan split can be specified by constantly many indices of objects in lists of length $O(f)$; newly separating one more edge can split at most two vertex fans. Use any fixed numbering on each chosen unlabelled representative. In particular the ordered data can include a list of at most $O(J+K)$ affected triangles, original boundary sides, new vertices and cap triangles; specifying the incidences of all the marked objects costs constantly many indices per object. After undoing these modifications, restore each removed degree-two gluing by giving two side numbers and an orientation bit. Give each remaining boundary side its original edge-class number and an orientation relative to that class. This covers high multiplicities as well as singletons. Additional vertex identifications, if any, can be recorded by a list of vertex pairs spanning each equivalence class, hence no more than the total number of new vertices from the fan separations. For positive-genus pieces the crude triangle description already supplies all the side and corner numbers. These data recover an isomorphic complex; canonical choices are unnecessary. Thus the total logarithmic excess over $f\log\lambda$ is at most
$$
 O\big((Jm+K)\log(f+2)\big)
 \le \epsilon f+C_\epsilon J\log^6(f+2),
$$
by (4) and the arithmetic-geometric mean inequality for the mixed term. This proves the lemma. $\square$

## 3. The random estimates

Set $u=\log n$, $F=\lceil u^{12}\rceil$, $\eta=1/40$ and choose $\gamma>0$ so small that $c\lambda\le e^{-5\gamma}$. A complex is called **small** if it has at most $4F$ faces. A **sheet** is a small strong subcomplex with all edge degrees two and $\chi=0$. The name includes singularities at vertices.

**Lemma 3.** With probability tending to one the following statements hold in $Y$:

1. Every small strong complex with $\chi\le2$ satisfies
$$
                  L+\eta l\ge \gamma f/u-6.                    \tag{5}
$$
2. Every small strong complex with $\chi\le2$ and $L+\eta l<\eta$ satisfies
$$
                        v-f/2\ge0.                            \tag{6}
$$
3. The sheets are pairwise vertex-disjoint and their total number of faces is at most $u$.

In addition, over the small strong complexes with $\chi\le1,\ l\le3,\ v-f/2<3/2$, the sum of $(3f)^3$ is $O_{\mathbb P}(n)$.

**Proof.** By Lemma 2 with $\epsilon=\gamma$, at most $n^v$ labellings and (2), the expected number for given parameters is bounded by
$$
 \exp\left(-4\gamma f+u\chi+(u/2-a_f)L+
              2a_f l+a_f(1+(-\chi)_+)\right),\qquad
           a_f=C_\gamma\log^6(f+2).                           \tag{7}
$$
Here $B=l-L$, and $a_f=o(u)$ uniformly for small complexes. There are polynomially many choices of the parameters for fixed $f$. For violations of (5) use the upper bound $\gamma f/u-6$ on $L$. The coefficient of $l$ becomes nonpositive, and the exponent is at most $-3\gamma f-u/2$ for sufficiently large $n$. For violations of (6), write $s=f/2-v\ge1/2$. Then $L\le0$, $(-\chi)_+\le s$, $|L|\le 2s+4$, and $l<1+|L|/\eta$. Hence the exponent is at most $-4\gamma f-su/2$ for large $n$. Both sums tend to zero.

Sheets have $\chi=L=l=0$, so (7) gives a summable bound even with an extra factor of $f$. Their total size is $O_{\mathbb P}(1)$. To see disjointness, first bound this size by any fixed constant. Every nonempty proper subcomplex $I$ of a sheet satisfies $v(I)-f(I)/2>0$. This is immediate if $I$ has no faces. Otherwise, if there are omitted faces, split their union into surfaces with boundary along the cut edges and split vertex fans. Every component has a boundary, by strong connectivity. Each boundary circle has at least three sides because the cut edges are distinct original edges and the graph is simple. In each connected piece with boundary length $b$, the number of interior vertices minus half its face count is $\chi_{\rm piece}-b/2<0$. Every vertex missing from $I$ gives at least one such interior vertex. Subtract from the equality for the whole sheet. A subcomplex containing all the faces is the whole sheet. In particular two distinct sheets cannot be nested, and a nonempty intersection gives strictly negative $v-f/2$ for their union. For bounded sizes this has probability $o(1)$ by the first moment. Letting the size bound tend to infinity proves the assertion.

Finally for the weighted count put $s=1-(v-f/2)\ge0$, using half-integrality. Since $\chi\le1,L\le3$, we have $B+(-\chi)_+=O(1+s)$. The expectation is bounded by $n$ times a convergent sum of a polynomial in $f$ times $\exp(-4\gamma f+O(a_f))$, absorbing $O(a_f)s$ into $us$. Apply Markov's inequality. $\square$

## 4. Retaining all the sheets

Assume from now on the high-probability assertions of Lemma 3. Let $T$ be the union of the sheets, including their edges and vertices. We first delete only redundant faces, always **outside** $T$.

**Lemma 4.** One can obtain a subcomplex $Y_0$ containing the full graph and $T$, with the same null-homotopic edge loops as $Y$, such that
$$
 H_2(T\cup R,T;\mathbb Q)=0                                   \tag{8}
$$
for every union $R$ of at most $2F$ remaining faces outside $T$ and their subfaces.

**Proof.** As long as (8) fails, take an inclusion-minimal nonempty support $R$ of such a relative cycle, represented by a rational chain $z$ on its faces. The space of relative cycles there has dimension one by minimality, and the faces are connected across edges not in $T$: otherwise a component by itself works. Every edge outside $T$ has degree at least two in $R$. If $\partial z\ne0$, it is a nonzero 1-cycle in a simple graph, so meets at least three edges of $T$. Let $T'$ consist of the sheets with at least one edge in $R$ and set $Z=T'\cup R$. This is strong and small. Since $T'$ has Euler characteristic zero, the relative Euler characteristic formula, with relative $b_0=0$ and relative $b_2=1$, gives $\chi(Z)\le1$. All edges of $Z$ have degree at least two, and each incidence of a new face with an edge of $T'$ subtracts one from $L$ in addition to any excess on other edges. Thus $L(Z)\le-3$, contradicting (6) by (2). We conclude that $z$ is an absolute cycle.

Now $R$ is a minimal rational 2-cycle, with all edge degrees at least two. Hence $\chi(R)=2-b_1(R)$ and (6) gives
$$
             B\le4-2b_1(R).                                   \tag{9}
$$
We show that some face of $R$ can be deleted without changing the null-homotopic edge loops. Here are the details, including the equality cases in (9).

* If $B=0$, separate the vertex fans. This gives a single closed surface (strong connectivity), orientable because the full rational cycle lifts. Its Euler characteristic is at least $\chi(R)\ge0$. A torus is possible only if no vertex was split and $\chi(R)=0$, making $R$ a sheet, which is impossible. For the sphere, deleting any face leaves a disc mapping into the remaining complex and filling its boundary.
* If $B>0$, let $J$ be the graph of edges of degree greater than two. The odd-degree edges, where degree refers to the number of incident faces, are the mod-two boundary of the sum of the faces. Hence they form an even subgraph in the graph-theoretic sense. By (9) and simplicity the possibilities are: a forest with one or two edges, each of even face degree; or a simple cycle of length three or four, all of whose edges have face degree three. Indeed a nonempty odd-edge subgraph uses at least three edges and any branching contribution beyond their minimum would cost at least two more.
* Split the face set into components using adjacency across degree-two edges only. The restrictions of $z$ to these components have boundaries supported on $J$. If there is more than one component, each boundary is nonzero by minimality. Thus in the forest case there is just one component, and in the cycle case there are at most two: any two nonzero boundaries on the single cycle are linearly dependent, yielding a cycle on at most those two components. With two components, each meets every edge of $J$, so at most one of them can have all its own edges of degree at least two, since the total degree on $J$ is three.
* A pure subcomplex with no edge of degree one must contain either both or neither of the faces at each original degree-two edge. It is therefore a union of entire components of the last partition. Choose a face in the unique proper nonempty such subcomplex if one exists, and otherwise choose any face. Removing its interior leaves a connected complex which collapses to a graph by successively removing free edge-face pairs: any nonempty residue of faces would contain a forbidden subcomplex. The graph has cycle rank $b_1(R)\le1$ by Euler characteristic and (9). The boundary of the removed face is rationally null-homologous in the remainder by $z$. In a connected graph of rank at most one this implies null-homotopy.

In all cases a redundant face outside $T$ can be removed. Repeat; there are only finitely many faces, and the assertions about small subcomplexes continue to hold. This proves the lemma. $\square$

Adjoin to $Y_0$ a separate cone on the **graph** of each sheet, using a private apex per sheet. Call the resulting simplicial complex $X$. The old faces of each sheet are retained. Every loop there can now be filled at linear cost, regardless of its original essentiality. The direction of comparison is
$$
 \{\text{old loops null in }Y\}=\{\text{old loops null in }Y_0\}
    \ \subseteq\ \{\text{old loops null in }X\}.                 \tag{10}
$$
No assertion that adjoining the cones preserves the fundamental group is needed.

## 5. A minimization on the image

Fix a union $Z$ of $T$ and at most $F$ old faces of $Y_0$ outside $T$, with their subfaces. Choose among the unions of faces $T\subseteq E\subseteq Z$ a minimizer of
$$
                L(E)+\eta l(E)-\theta f(E)/u,\qquad
                      \theta=\eta\gamma/20 .                    \tag{11}
$$
The empty union has value zero. Let $E^+$ include also all the new cones. We claim:

* Every edge loop in $E^+$ that contracts in $E^+$ has a filling there of area at most $C u^2$ times its length.
* For any union $W$ of faces of $Z$ outside $E$, write $d_a(W)$ for the face degrees and define
$$
 \begin{split}
 L_E(W)&=2\#\{a\notin E:d_a(W)>0\}-3f(W),\\
 l_E(W)&=\#\{a\notin E:d_a(W)=1\}.
 \end{split}
$$
Then
$$
              L_E(W)+\eta l_E(W)\ \ge\ \theta f(W)/u.            \tag{12}
$$

The second assertion follows immediately by comparing $E\cup W$ with $E$: the change of $L$ is exactly $L_E(W)$, and edges already present cannot increase the leaf count.

For the first, call a strong component of $E$ containing any sheet a sheet component. Every such component $A$ has $\chi(A)\le0$ by (8), using the union of the sheets in that component for the relative subcomplex. Indeed the same relative chain kernel is zero there: any other sheet is edge-disjoint from $A$. Comparing $A$ with just its sheets in (11) gives
$$
                    L(A)+\eta l(A)\le \theta f(A)/u.
$$
For an ordinary component the same inequality follows by comparing with the empty set, and $\chi(A)\le1$ by (8). All these comparisons are componentwise since edges do not overlap. By (5),
$$
 f(A)\le 6u/(\gamma-\theta),\qquad
              L(A)+\eta l(A)<\eta.
$$
Consequently $L\le0$ and (6) applies. If $\chi\le0$ then $\chi=L=0$ and $l=0$, so $B=0$ and this is a sheet. In particular no extra face belongs to a sheet component. Every ordinary component has $\chi=1,\ L\ge-2$, and $l+B=O(1)$.

Here is an explicit filling estimate for an ordinary component $A$. It contains no sheet and has $b_2=0$. Repeatedly collapse a free edge and its face. A traversal of the deleted edge can be replaced by the other two edges of that face. **Per original traversal**, at most $O(f(A))$ replacements are made, despite possible repetition in the new path. To see this, make a directed dependency graph from each deleted edge to the other two edges of its face. It is acyclic, by deletion order. At each edge subsequently deleted the indegree is at most its original face degree minus one, because its own deleting face is not a predecessor. Thus a given deleted edge is reached along at most
$$
               \prod_{a:d_a(A)>2}(d_a(A)-1)\le 2^{B(A)}
$$
paths from the starting edge: count paths backwards, branching only at these exceptional edges, or induct along the order of deletion. Each step costs one face and increases length by one.

The remaining faces split into strong components $U$ with no free edges. Each has $b_2=0$ and satisfies (6). If $\chi(U)\le0$ it would be a sheet. Hence $\chi(U)=1$ and $B(U)\le2$. Parity as in Lemma 4 leaves either all degrees two or just one edge of degree four. In the latter case contract this one edge. Its incident triangles turn into digons, and the other faces remain triangles. More precisely, collapse this closed interval to a point; the two other sides of each incident triangle are distinct and now have the same two endpoints, but are **not** identified. No other triangle contains both endpoints, by simplicity. We have a polygonal complex, with every surviving edge incident to exactly two faces and every face a triangle or digon with distinct cyclic corners. Every vertex link is a union of circles (two parallel link edges are allowed); splitting it into these components produces closed surfaces. The quotient before this split is obtained just by re-identifying vertices. Contraction subtracted one vertex and one edge, hence preserved $\chi=1$. If the fan splits added $a$ vertices and produced $j$ surfaces, their Euler characteristics sum to $1+a$, and $a\ge j-1$ since the quotient is connected. This description also applies in the all-degree-two case. As contraction of one edge is a homotopy equivalence and vertex identifications add at most a free graph factor to the fundamental group, each of the surfaces has rational $b_1=b_2=0$. By the classification of surfaces each is a projective plane (in particular $a=j-1$).

In such a surface a contractible edge loop lifts to the spherical double cover. Split its walk at repeated vertices into simple cycles and retracings; each simple cycle can be filled on the sphere with at most twice the number of surface faces. This gives cost $O(f(A))$ per edge. Contracting the one exceptional edge does not charge an extra factor on returning: contract it as part of a spanning tree, so each digon still costs its one original triangle. Equivalently insert the contracted edge as necessary between lifts of consecutive sides; tree backtracks cost no faces. Finally in a union of pieces attached only at vertices, with possible additional graph edges, the same linear estimate holds with the largest of the piece constants. This follows by free-product normal form, or by replacing each vertex identification by a connecting tree of intervals and reducing null excursions in the resulting graph of spaces with point attachments. The sum of the lengths charged inside pieces is at most the original length. The same reasoning applies between the strong components of $E$, with the cone-enlarged sheets having cost at most one face per edge by coning. Together with the replacement estimate this proves the first assertion.

## 6. Multiplicities and the local-to-global step

Use combinatorial area: a filling has one unit of area per triangle, with free backtracking costing zero. We use usual planar van Kampen diagrams, allowing cut vertices and trees. A least-area diagram can be taken reduced, so across an interior paired side the two face images are distinct, since equal images would give a cancellable pair. See [McCammond–Wise, Lemmas 2.16–2.17](https://web.math.ucsb.edu/~mccammon/papers/fanladder.pdf#page=12). This area is also the simplicial filling area of [BHK, Definitions 3.3–3.5](https://arxiv.org/pdf/0711.2704#page=4) for edge walks: the outer boundary circuit may repeat vertices and edges, as in the mapping-cylinder definition. For precision, any simplicial filling in that definition bounds the combinatorial area by its number of faces. Indeed the mapping cylinder is a disc, and a collar imposes the same boundary word; each face mapped degenerately contributes only free cancellation. In the opposite direction take a minimal combinatorial diagram for an edge walk without collapsed sides. There are no loop edges since every edge maps to an edge of the simplicial target. If two different edges have the same endpoints they bound a digon in the plane. It contains at least one face and the two edges have identical images in like directions. Removing the inside and folding the two sides together saves faces, with the boundary word preserved (a side used twice then contributes a retracing). This surgery is planar: the closed digon can be shrunk to an interval by collapsing parallel transverse intervals between corresponding side points, preserving the cyclic order of all attachments. Thus the diagram has a simple graph. Nor can two faces occupy the same vertex triple, by planarity with the exterior left unfilled. It is now simplicial. The outside walk, traversing a bridge twice, has mapping cylinder a disc: adding the collar amounts to thickening the planar diagram, with one sector for each visit to a vertex. For a walk with collapsed steps restore them by pausing at the corresponding vertices of the outside walk, inserting sectors collapsed at their inner ends. A constant walk uses the one-point diagram. This proves the comparison, with backtracks free and with no increase in length required. The direct proof in the appendix avoids any need to change area conventions.

Take a reduced least-area diagram over $X$ of area at most $F$. Use in §5 the union $Z$ of $T$ with its old face images outside $T$. In any patch of this diagram consider only occurrences of faces outside $E^+$. Let $m_\sigma$ be the number of occurrences in this selection with image $\sigma$. For every edge $a$ not in $E^+$ sort the incident face multiplicities as $M_1\ge M_2\ge\cdots$, padding with zeros. These numbers depend on $a$. Let $b_a$ count the sides over $a$ not paired in the selection. Reducedness gives
$$
                M_1-\sum_{i\ge2}M_i\le b_a.                       \tag{13}
$$
There is no contribution to $b_a$ from contact with an $E^+$-face. Thus $\sum b_a$ is at most the perimeter of the patch.

Write $\delta=2\eta=1/20$ and $\beta=1-\delta$. Apply (12) to the faces with $m_\sigma^\beta>s$ and integrate over $s\ge0$. The time that edge $a\notin E^+$ is present is $M_1^\beta$, and the time for which it is a leaf is $M_1^\beta-M_2^\beta$. Discarding nonpositive terms from sides on $E^+$ gives
$$
 \frac{\theta}{u}\sum_\sigma m_\sigma^\beta
 \le \sum_{a\notin E^+}\left(
 M_1^\beta-\sum_{i\ge2}M_i^\beta+\eta(M_1^\beta-M_2^\beta)
 \right)
 \le (1+\eta)\sum_{a\notin E^+} b_a.                             \tag{14}
$$
Here is the second inequality. If $0<M_1\le\sum_{i\ge2}M_i$, then
$$
 \sum_{i\ge2}M_i^\beta\ge M_1 M_2^{-\delta}
   \ge M_1^\beta+\delta(M_1^\beta-M_2^\beta).
$$
For the latter bound set $x=\log(M_1/M_2)$ and use $e^{\delta x}-1\ge\delta x\ge\delta(1-e^{-\beta x})$. If $M_1$ is larger, reduce it to the sum of the rest. It stays at least $M_2$ and decreases by at most $b_a$ by (13); its power decreases by at most $b_a$ since the arguments are nonnegative integers. This includes $M_2=0$. The concave power is what pays for the leaf term in (12).

Let $b$ be the boundary length of the full diagram and $m_0$ its number of triangles outside $E^+$. By (14),
$$
                m_0\le C u F^\delta b.                            \tag{15}
$$
Also, any simple circuit of diagram edges mapping to $E^+$ encloses **only** faces mapping to $E^+$: apply (14) to the inside with zero right side. This last assertion is important since merely bounding the total boundary size of subsurfaces with holes would not justify replacing them by discs.

More explicitly, take the planar subgraph of all edges of faces mapping to $E^+$. Every simple circuit in it bounds a filled region of such faces by the preceding assertion. For each connected component, its outside walk therefore bounds its entire filled region, possibly joined at cut vertices. One may split the outside walk there into simple circuits with disjoint interiors covering the region. Indeed there are no holes, and there are no bridges since every edge of this subgraph belongs to a triangle. No component can lie strictly inside a circuit of another. The sum of the lengths of these outside walks is at most $b+3m_0$, by charging sides either to the original boundary or to neighbouring outside faces. Apply the first assertion of §5 to each circuit; minimality of the original diagram bounds the area inside by the cost of the replacement. Equivalently one uses subadditivity of area under pasting along boundary circuits, so the cheaper replacements need not have embedded images.

It follows that every loop of least filling area at most $F$ satisfies
$$
           \operatorname{Area}\le m_0+C u^2(b+3m_0)
                    \le C' u^{3+12\delta} b.                     \tag{16}
$$
Here $3+12\delta=3.6$. The local-to-global theorem [BHK, Theorem 3.11] now gives
$$
          \operatorname{Area}\le \lceil u^5\rceil b                           \tag{17}
$$
for every contractible edge loop in $X$, for large $n$. Indeed take their $\rho=\lceil u^5\rceil$: the required local range is $44\rho^2$, below $F$, and the required local linear constant is $\rho/44$, above that of (16). We make no claim that the same isoperimetric estimate holds before coning the sheets.

## 7. Which small images account for triangular loops?

By (10) and (17), every old triangular loop null in $Y$ has a reduced filling in $X$ with at most $3\lceil u^5\rceil$ triangles. The boundary is simple, so the filling diagram fills a Jordan triangle in the plane, without dangling trees, and the triangle occurrences are connected by adjacency across edges.

In its image keep the old faces outside the sheets, and whenever a sheet face or new cone face is used replace that face by the **whole old sheet**. Also adjoin any sheet having an edge in a retained face. This is a small strong old complex $W$: adjacent faces still either have a common edge or lie in the same sheet after the replacement. An apex edge is incident only with cone faces of one sheet. The three old boundary edges are covered. By (8), $\chi(W)\le1$; if a sheet is present, $\chi(W)\le0$. No sheet edge is a leaf. Each other leaf needs a boundary side by reducedness. Thus
$$
                l(W)\le3,\qquad v(W)-f(W)/2\le5/2.
$$

Write $\mu=v-f/2$. Equality $\mu(W)=5/2$ requires $\chi=1$, exactly three leaves, and $B=0$. In this case $W$ is itself a triangulated disc. Indeed separating fans gives a connected surface with nonempty boundary, of Euler characteristic at least one, forcing a disc and no splitting at all. Its three boundary sides must be precisely the three given edges. It is an embedded disc in $Y$.

The next value $\mu=2$ is impossible. It would require $\chi=1$ and $(l,B)=(2,0)$ or $(3,1)$. Two edges do not form a mod-two cycle. In the second case the three leaves exhaust the boundary triangle, so adding just one odd-degree edge cannot give a mod-two cycle either. For $\mu<3/2$, Lemma 3 gives just $O_{\mathbb P}(n)$ loops altogether, since $(3f)^3$ bounds the number of possible boundary triples.

**The first correction.** We claim that for a loop not bounding an embedded disc, every remaining possibility, $\mu=3/2$, belongs to $\mathcal P$. Here $\chi=0,\ L=3$ or $\chi=1,\ L=1$. No sheet can occur: it would force $\chi\le0$ and hence $l=3,\ B=0$, whereas any strong extension of a sheet has a branching edge and a sheet itself has no leaves. Thus the filling uses only faces of $W$, and $H_2(W)=0$ by (8). Cap the marked circuit by an additional triangle $\tau$; it is not already a face. The new complex $W'$ has $b_2=1$ since the circuit bounds a rational chain in $W$. A generator of this cycle space has nonzero coefficient at $\tau$.

If $L=3$, then $l=3$ and $B=0$ before capping. Every edge of $W'$ has degree two, and $\chi(W')=1$. After splitting fans we have a connected orientable closed surface (the rational cycle lifts through the split). This is a sphere with one more vertex than $W'$. Removing $\tau$ gives a disc, and identifying the two split vertices recovers $W$.

If $L=1$, parity and the fact that every leaf lies on the marked circuit give two options:
* two leaves and a single degree-three edge. The latter must be the third edge of the circuit;
* three leaves and a single degree-four edge. Two degree-three edges instead would give a nonzero mod-two cycle of length two after subtracting the three leaves.

In either case $W'$ has $\chi=2$ and exactly one exceptional edge $e$ of degree four; all other edges have degree two. Thus $b_1(W')=0$. Join faces using only degree-two edges. If there is more than one component, each must meet $e$, and each uses it evenly by mod-two parity in that component. Thus there are exactly two components, both of degree two throughout. The one containing $\tau$ carries a nonzero rational cycle: the restriction of the cycle to it has boundary supported on the single edge $e$, hence zero. It also has $b_1=0$, since the two components meet only in the edge and possibly other isolated vertices, so their first homologies inject by Mayer–Vietoris. Splitting fans in the component of $\tau$ therefore gives a sphere with no splitting needed ($\chi=2$ already). This would give an embedded disc by removing $\tau$, contrary to assumption.

In the remaining case the cycle coefficients on the faces of $W'$ all have the same nonzero absolute value, by propagation across degree-two edges. Orient the faces accordingly. At $e$ we have two sides in each direction. Glue them in two opposite-direction pairs, retaining all other gluings, and split vertex fans. This leaves a connected surface: before the new pairings the face graph using the degree-two edges was connected, and a fan split cannot break a path in this graph (join face centres by paths through open edge interiors, avoiding all vertices). This argument also proves the connectedness after splitting fans in the preceding cases. Every edge is now two-sided, the circular link components were split, and the chosen orientations agree. The resulting orientable surface has Euler characteristic
$$
                     \chi(W')-1+a=1+a,
$$
where the one extra edge is the second copy of $e$, and $a\ge0$ counts extra vertices. Thus this is a sphere and $a=1$. There are no loops, and the only potential parallel pair would be the two copies of $e$. If the two copies are parallel, they form a Jordan digon. Since both sides of it must be filled, the faces cannot be connected across the edges other than these copies, a contradiction. Hence the sphere is simplicial (the triangle triples were already distinct in $W'$). Removing $\tau$ now gives an embedded abstract disc, and $W$ is obtained from it by a single vertex identification with at most one edge lost. This proves the claim.

**Conversely**, every member of $\mathcal P$ kills its marked circuit, yet no embedded disc on that circuit lies inside it. To see this, cap the original disc before the identification. This is a simplicial sphere. Its cap does not become an old triangle after the identification: a triangle other than the cap could become the marked triple only by identifying its third vertex with the missing boundary vertex, losing at least two edges to their common neighbours. All edges of the capped sphere persist distinctly in the quotient except possibly one merged pair. Even after removing the dual adjacencies across those at most two edges, the original faces are connected: otherwise the mod-two boundary of a nonempty proper set of sphere faces would be supported on at most two edges, which is impossible. Thus a rational cycle on the capped quotient is determined by its coefficient on the cap. One such cycle exists, supported on every face, by pushing down the oriented sphere. It follows that every rational filling of the marked circuit by the available triangles uses all of them. But the whole uncapped quotient is not a disc, since $\mu=3/2$ rather than $5/2$. This proves the converse. In particular, two copies from $\mathcal P$ on the same boundary cannot be properly nested.

## 8. The number of triangulated boundaries

Let $Z_k$ count embedded discs with triangular boundary and $k$ internal vertices, counting discs rather than just boundaries. Each uses $2k+1$ faces. With $t_k$ as in §2,
$$
 \mathbb E Z_k=\binom n3\binom{n-3}{k}t_k(c/\sqrt n)^{2k+1},
 \qquad
 n^{-5/2}\mathbb E Z_k\ \le\ \frac c6\,\frac{t_k}{k!}c^{2k},       \tag{18}
$$
with convergence to the right side at fixed $k$. The majorant is summable since $c^2\Gamma<1$.

Here are details for passing to different boundaries. A nonempty subcomplex $I$ of an embedded triangulated disc has $v(I)-f(I)/2>0$: its graph is simple planar, and $3f(I)\le 2e(I)$. Thus for a fixed cutoff $k\le K$, two discs sharing a face have union with $v-f/2<5$. There are only finitely many union types with markings for fixed $K$, so their expected ordered pair count is $o(n^5)$. Pairs with disjoint face sets are independent. This proves variance $o(n^5)$ for $\sum_{k\le K}Z_k$.

Two different discs with the **same** boundary have expected pair count $O_K(n^2)$ in this range. Indeed their intersection $I$ contains the common boundary and is proper in at least one of the discs. In that disc split the omitted faces into surfaces along the cut, as in Lemma 3. Every omitted vertex is internal to the omitted region because the original boundary is retained. Each component has at least three boundary sides, so the number of omitted vertices is at most half the number of omitted faces minus $1/2$. Therefore $v(I)-f(I)/2\ge3$, and the union has $v-f/2\le2$. This proves the pair bound. By Chebyshev and Markov we now have the limit for distinct boundaries at each fixed cutoff, and by (18) we may let the cutoff tend to infinity. This proves the second assertion of (1), by §7 and the bound $O_{\mathbb P}(n^{3/2})$ obtained next.

**Counting pinched discs.** The expected number of copies of a given $P\in\mathcal P$, **as marked images**, is
$$
 \frac{(n)_{v(P)}}{|\operatorname{Aut}_\partial(P)|}
             (c/\sqrt n)^{f(P)}
 \ \le\ n^{3/2}\frac{c^{f(P)}}{|\operatorname{Aut}_\partial(P)|}.
$$
Here $(n)_v$ is a falling factorial; the bound is asymptotically attained at fixed $P$. The copies of an image are counted once even if there is more than one choice of disc lifting it: the denominator counts the label-preserving ambiguity in embeddings of the **image**, and $\mathcal P$ lists this isomorphism type only once. The majorant after division by $n^{3/2}$ is summable. Indeed for $f=2k+1$ there are at most $(k+3)^2 t_k/k!$ types by choosing a labelled boundary on a disc with unlabelled interior, then a pair. The sum is positive: in the boundary of an octahedron remove one face and stellarly subdivide two mutually opposite remaining faces. Identifying their two new centres loses no edge and no face, since their neighbours are disjoint.

For a fixed bound on $f(P)$, the copy counts divided by $n^{3/2}$ converge in probability to their respective constants. To see this, lift any nonempty intersection $I$ to a subcomplex of the defining disc of one of the copies, taking all preimages of the vertices and the corresponding faces. The face count is unchanged and the vertex count increases by at most one. The simple planar bound above gives $\mu(I)\ge1$ if there is a face (the lifted complex has $\mu\ge2$), also true if there are only vertices or edges. Thus pairs sharing faces have expected count $O(n^{3-1})$ for the bounded types, proving concentration by the same variance argument. For two distinct copies on the same boundary the intersection is proper by §7. Its lift includes the boundary; by the omitted-region estimate above, the lift has $\mu\ge3$. Hence $\mu(I)\ge2$, and the union has $\mu\le3-2=1$. Such pairs have expected count $O(n)$.

Nor do competing embedded discs, of **any** size, affect this limit for bounded $P$. Fix one copy and condition on its presence. For a competing disc with $k$ interior vertices, let $a$ be the number of shared vertices (including the three boundary vertices), and $b$ the number of shared faces. The intersection is proper in that disc by §7. Thus $a-b/2\ge3$. There are at most
$$
 C_P (k+3)^{v(P)}(t_k/k!)\,n^{k+3-a}
$$
choices for the disc with the indicated intersection sizes: fix the outer order, use the unlabelled interior count, choose the locations of shared vertices and then label the others. Each requires $2k+1-b$ further faces. The exponent of $n$ in the resulting bound is
$$
                 k+3-a-(2k+1-b)/2=5/2-(a-b/2)\le-1/2.
$$
As $b\le f(P)$, the sum over $k$ converges after extracting $n^{-1/2}$ by the same geometric margin as in (18). Multiplying by the expected number of copies of bounded types gives $O(n)$ competing pairs. Thus these copies count distinct, non-disc boundaries up to a negligible error. The summable majorant lets us remove the bound on $f(P)$ by Markov's inequality. Section 7 leaves only $O_{\mathbb P}(n)$ further boundaries. This proves both limits. $\square$

## Appendix. A direct local-to-global argument for (17)

The following proof uses only planar combinatorial diagrams. It is a version of the short-cut and rectangle method of [BHK, Appendix 2], with surplus room in the constants. Let $P=\lceil u^5\rceil$, $a=100P$, and suppose (16) holds for least areas up to $F$. Thus in this range the area is at most $P/10$ times the perimeter and $F/P^2\to\infty$.

If a least-area diagram has area $f>Pb$, choose such an example first with $f$ smallest and then with perimeter $b$ smallest. It is a genuine triangulated disc: at a repeated outside vertex one splits into planar subdiagrams with lengths adding to $b$ and areas adding to $f$, each minimal by pasting. One part would still violate the bound with smaller area or, if the other part has zero area, smaller perimeter. A dangling tree can likewise be discarded. The outside circuit is therefore simple. Replacing one outside edge by the other two sides of its incident face gives a walk of length $b+1$ and least area $f-1$: removing that face gives the upper bound and pasting it back gives the lower bound. Consequently
$$
                     F<f\le P(b+1)+1,
$$
so $b/a\to\infty$.

A chord is a simple edge path between different boundary vertices meeting the boundary only at its ends and not using a boundary edge. It cuts the disc into two discs of strictly smaller positive areas, each least for its walk by pasting. Write $r\le b/2$ for the shorter boundary arc length and $h$ for the chord length. If $r\le1000a$ then $h\ge r/2$. Indeed, if $r\le1000a$ and $h<r/2$, the area on the shorter side is at most $P(r+h)\le150000P^2<F$ by minimality of the counterexample. Using the local estimate on this side and minimality on the other gives
$$
              f\le(P/10)(r+h)+P(b-r+h)<Pb.
$$

If there is a chord of length $h\le4a$ with $r>1000a$, choose one with $r$ smallest. Work in its shorter-side disc $D'$ with distinguished arc $I$ of length $r$; its remaining boundary is this chord. Otherwise work in the original disc $D'$ and take $I$ to be its whole cyclic boundary, $r=b$. In the first case omit the first and last $8a$ edges of $I$ to give the central arc. In the second case call the whole circle central.

For central vertices any path in $D'$ of length strictly less than $4a$ has length at least half the distance between its ends along $I$ (use cyclic distance in the whole-disc case). Indeed use a shortest such path and split at **every** visit to the original boundary; the segments are boundary edges or chords. In the shorter-side case the path cannot reach an endpoint of $I$: up to its first such visit every segment has arc distance strictly less than $r$ and therefore costs at least half that distance, by the preceding paragraph and the minimal choice of $r$. The length would be at least $4a$. Thus all segments obey the same estimate, and the triangle inequality along $I$ proves the claim. In the whole-disc case it holds directly by absence of a short chord on a large arc. Also a central vertex cannot be within distance less than $a$ of the chosen chord: follow a path to the chord and then go to its nearer endpoint along it, using less than $a+2a<4a$ edges.

Pack at least $r/(8a)$ disjoint consecutive blocks of $6a$ edges in the central arc (the integer count is at least $\lfloor(r-16a)/(6a)\rfloor$). Each block gives four successive sides $L,I_0,R,H$ of $D'$: the first three are its three consecutive portions of length $2a$ and $H$ is the rest of the boundary. Opposite sides have graph distance at least $a$. For $L,R$ this follows from the intervening $2a$ edges, and for $I_0,H$ from $L,R$ and the distance to the chosen chord. For the latter comparison a path starting in $I_0$ and ending in a discarded end portion of $I$ also costs at least half its arc distance if shorter than $a$: it cannot hit an endpoint by the same first-visit argument.

Map the vertices of $D'$ to the square $[0,a]^2$ by their distances to $I_0$ and to $L$, each truncated at $a$, and extend affinely on faces. The first coordinate is $0$ on $I_0$ and $a$ on $H$; the second is $0$ on $L$ and $a$ on $R$. Thus the boundary has degree one up to sign around every interior point, by straightening the image on each side of the square, and the map covers the square. Each face has image of area at most one because both coordinates change by at most one across an edge. Hence at least $a^2$ faces meet the open square, each with a vertex of distance less than $a$ from $I_0$. No face is charged to two blocks: the middle portions have arc separation at least $4a$, whereas a common face would give a path between them of at most $2(a-1)+1$ edges.

The area of $D'$ is therefore at least $ar/8$. For a shorter-side disc this exceeds $P(r+4a)$, contradicting minimality of the counterexample; for the whole disc it exceeds $P(b+1)+1$, again a contradiction. This proves (17) directly.

## References

- [BHK] E. Babson, C. Hoffman and M. Kahle, [The fundamental group of random 2-complexes](https://arxiv.org/abs/0711.2704), Definitions 3.3–3.5, Theorem 3.11 and §5.
- A. Costa and M. Farber, [Large random simplicial complexes, II; the fundamental groups](https://arxiv.org/abs/1509.04837), in particular their discussion of minimal cycles.
- V. Dujmović, P. Morin and D. R. Wood, [Layered Separators in Minor-Closed Graph Classes with Applications](https://arxiv.org/abs/1306.1595), Lemma 1 and Theorem 14.
- Z. Luria and Y. Peled, [On simple connectivity of random 2-complexes](https://arxiv.org/abs/1806.03351), Theorems 1.1, 1.2 and 2.1, Conjecture 1.3.
- J. P. McCammond and D. T. Wise, [Fans and ladders in small cancellation theory](https://web.math.ucsb.edu/~mccammon/papers/fanladder.pdf), §§2–3.
- W. T. Tutte, [A census of planar triangulations](https://doi.org/10.4153/CJM-1962-002-9), *Canadian Journal of Mathematics* 14 (1962), 21–38.
