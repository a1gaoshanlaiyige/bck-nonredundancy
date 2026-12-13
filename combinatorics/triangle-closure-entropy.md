# Many triangular closures from planar diagrams with multiplicity

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

**中文导读。** 在固定的完全图上加一些三角面，再把所有已经零同伦的三角形记下来，能得到多少种不同记录？答案的对数是 $n^{5/2}\log n$ 量级。困难是一个很大的填充圆盘可以多次使用同一个面，不能把它当成随机复形里嵌入的圆盘来数。这里先按不同面的集合数分叉曲面，再把面重数取略小于一次的幂。这个微小的凹性恰能补回低重数面产生的误差。随机模型需要删面；结论不声称原始随机复形在同一参数下不单连通。

## 1. Statement

Fix a graph $G$. For a family $X$ of its triangles, use the same letter for the 2-complex with 1-skeleton $G$ and triangular faces $X$. Write $\mathrm{cl}(X)$ for the triangles of $G$ whose boundary loops are null-homotopic in $X$. Attaching all these faces does not change the fundamental group, by van Kampen. In particular this is a closure operator. Vertices are labelled.

**Theorem 1.** For $G=K_n$ or the balanced complete tripartite graph $K_{n,n,n}$, the number of possible $\mathrm{cl}(X)$ is

$$
 \exp\big(\Theta(n^{5/2}\log n)\big).
$$

For the lower bound one can insist that the generating complexes $X$ be diagrammatically reducible: no nonempty reduced spherical diagram maps to $X$. They have $\Theta(n^{5/2})$ faces and their closures have $O(n^{5/2})$ faces.

In particular one gets the same lower bound on the number of distinct **kernels** of the maps $\pi_1 G\to\pi_1 X$ and even just on the different restrictions of these kernels to triangles (based by fixed paths). This is not by itself a count of unmarked groups.

**Theorem 2 (alteration).** There is an absolute $c_0>0$. Independently include each triangle with probability $c/\sqrt n$, with $0<c<c_0$ fixed. Given $\varepsilon>0$, for all sufficiently large $n$, with probability at least $1-\varepsilon$ one can delete at most $C_\varepsilon n^2$ faces to obtain $X$ with

1. every reduced planar disc diagram over $X$ having area at most $C\log n$ times its boundary length;
2. no nonempty reduced spherical diagrams;
3. $|\mathrm{cl}(X)|\le C_\varepsilon n^{5/2}$.

The first two conclusions also hold after any further deletions. Here and below constants can depend on the fixed choice of $c$.

The distinction between a triangulated embedded disc and a null-homotopy in a random 2-complex is important; see [Babson, Hoffman and Kahle](https://arxiv.org/abs/0711.2704) and [Luria and Peled](https://arxiv.org/abs/1806.03351). Theorem 2 is about an alteration at a fixed small multiple of $n^{-1/2}$. The deleted relations are **not** asserted to be redundant, so this is not a lower bound on the simple-connectivity threshold at that scale for the unaltered model. The two uses of classical diagram and graph theory in the proof below are the reduced-disc version of van Kampen's lemma and the planar separator theorem.

## 2. A small-complex count

A pure complex below consists of its $f>0$ distinct triangular faces and their subfaces. It need not be induced. Let $v,e$ count vertices and edges, let $d_a$ be the number of triangles containing edge $a$, and put

$$
 l=\#\{a:d_a=1\},\quad B=\sum_a(d_a-2)_+,\quad
 D=2e-3f=l-B,\quad h=b_1(-;\mathbf F_2).
$$

For a connected complex with $b_2=j$ over the same field,

$$
 v-f/2=1+j-h+D/2. \tag{1}
$$

We will count two classes of connected pure complexes: those with $b_2=0$, and inclusion-minimal supports of nonzero mod-two 2-cycles. The latter have $b_2=1$ (two different nonzero cycles could be added), all edge degrees even, and in particular $l=0$. Minimality implies connectivity even by edge adjacency of faces.

**Lemma 3.** For either class the number of unlabelled possibilities with given $f,l,B,h$ is at most

$$
 C_0^f (f+1)^{C_1(1+l+B+h)}. \tag{2}
$$

*Proof.* Keep the gluings of pairs of triangles across degree-two edges, leaving all other triangle sides unglued. At each vertex separate the resulting fans, that is, split the vertex according to the connected components of its link. This is a disjoint union of triangulated compact surfaces, possibly nonorientable, with at most

$$
 L=l+\sum_{d_a\ge3}d_a\le l+3B
$$

boundary sides. Indeed the links are now intervals or circles. A closed surface component would support a nonzero binary 2-cycle in the original complex. Thus either it comprises the entire face set (one surface), or all surface components have boundary. Their number $r$ is at most $1+L$.

Let $b\le3B$ be the increase of the edge count and $a$ the increase of the vertex count. The Euler characteristic of the disjoint union is $\chi'=1+j-h+a-b$. Consequently

$$
 a\le 2r+h+b,\qquad
 \sum_{\text{components }i}(2-\chi_i)\le 2r+h+b.
$$

Cone off the boundary circles, adding at most $L$ faces. The sum of the Euler genera of the resulting closed surfaces is bounded by the second right hand side. One can remember the caps and undo the vertex and edge splittings using $(f+1)^{O(1+l+B+h)}$ choices: mark the added faces and specify the pairs of labels to be identified, including endpoint alignments when needed. There are only $O(f)$ objects before these identifications.

For clarity, a connected triangulated closed surface with $s$ triangular faces and Euler genus $g$ has at most $C^s(s+1)^{O(1+g)}$ unlabelled descriptions. Choose a spanning tree in the dual graph and glue the triangles along this tree first. This gives a triangulated polygon with $s+2$ sides; the rooted plane tree and choices of sides and orientations use at most $C^s$ descriptions. No vertex is internal at this stage, since a full vertex link would give a dual cycle. Pairing the polygon sides must now give a connected one-face map. By Euler's formula its graph has excess $E-V+1=g$. Encode that map by a spanning tree with its cyclic orders, the $g$ additional edges, and a twist bit for each edge. In detail, take local orientations of vertex discs and represent edges by bands. The tree orders are encoded by a rooted plane tree (the one-vertex case is allowed); insert the other $2g$ band ends successively in slots, with $O(s)$ choices per end. Cyclic orders and twists determine the boundary walk of the thickened graph; starting side and direction of its single boundary walk recover the polygon pairing. This accounts for nonorientable surfaces as well. Ordering the components and summing over their sizes and genera costs at most another $(f+1)^{O(r+L+1)}$ choices. The desired bound follows. $\square$

## 3. Altering the random complex

Write $u=\log n$, $F=\lceil u^4\rceil$, and $\eta=A\log u/u$ for a sufficiently large absolute $A$. We will keep the following inequality for **every** pure subcomplex on at most $F$ faces:

$$
 D+\eta l\ \ge\ f/u. \tag{3}
$$

The cost of doing so is small. Count in the original random complex:

* all minimal supports of nonzero 2-cycles of size at most $F$;
* all connected pure complexes of that size with $b_2=0$ violating (3);
* all connected pure complexes of that size with $b_2=0$ and $l\le3$, weighting each by $(3f)^3$.

The expectations of these three counts are, respectively,

$$
 O(n^2),\qquad O(n),\qquad O(n^{5/2}). \tag{4}
$$

Indeed at most $(3n)^v$ labellings of any shape are necessary, and the probability of its faces appearing is $(c/\sqrt n)^f$. By (1) and (2), a fixed set of parameters, **before** the optional weight, contributes at most

$$
 (C_2 c)^f n^{1+j}\,(f+1)^{C_1}
 \exp\left[-(u-a_f)h+2a_f l+(u/2-a_f)D\right],
 \qquad a_f=C_1\log(f+1). \tag{5}
$$

Here $v\le3f$. For the first count $l=0,D\le0$. For the second use $D<f/u-\eta l$; then the exponent is at most $f/2$, since $a_f\le5C_1\log u$ for large $n$ and $A$ can be taken greater than $50C_1$. For the last, return to $D=l-B$: the exponent is at most $3u/2+3a_f$ because $l\le3$. The number of parameter tuples and the extra weight are polynomial in $f$. Taking $c_0$ small enough and summing a convergent series proves (4).

Delete one face from each witness in the first two counts, allowing repetitions. Every surviving small connected pure subcomplex now has $b_2=0$ and satisfies (3). Summing over connected components gives (3) without any connectivity restriction. Markov's inequality bounds the cost and the third count simultaneously as in Theorem 2. It remains to explain why the third count really controls the closure in spite of arbitrary multiplicities.

## 4. The multiplicity estimate

Consider a patch of at most $F$ triangles of a diagram over $X$. These are occurrences, not necessarily distinct images. All sides are either paired internally with a side mapping to the same edge, or left on the boundary. We need only that the triangles on the two sides of each pairing have **different** images, as in a reduced diagram over a simplicial complex. No topological condition on the patch is needed.

Let $m_\sigma$ be the number of occurrences of face $\sigma$. For each image edge $a$ sort the multiplicities of the incident faces as $M_1\ge M_2\ge\cdots$, padding with zeros. This notation is local to $a$. Let $b_a$ count unpaired sides mapping to $a$. Then

$$
 M_1-\sum_{i\ge2}M_i\le b_a. \tag{6}
$$

A direct sum of (3) over ordinary multiplicity levels would introduce an uncontrolled loss $\eta\sum_a(M_1-M_2)$. Instead put $\delta=2\eta<1/2$, $\beta=1-\delta$. Integrate (3) for the subcomplexes on faces with $m_\sigma^\beta>s$, $s\ge0$. Each edge is counted for time $M_1^\beta$ and is a leaf for time $M_1^\beta-M_2^\beta$. Hence

$$
 \frac1u\sum_\sigma m_\sigma^\beta
 \ \le\ \sum_a\left[
 M_1^\beta-\sum_{i\ge2}M_i^\beta
 +\eta(M_1^\beta-M_2^\beta)\right]. \tag{7}
$$

Each bracket is at most $(1+\eta)b_a$. First suppose $M_1\le\sum_{i\ge2}M_i$ and $M_1>0$. Then $M_2>0$ and

$$
 \sum_{i\ge2}M_i^\beta
 \ \ge\ M_1 M_2^{-\delta}
 \ \ge\ M_1^\beta+\delta(M_1^\beta-M_2^\beta).
$$

For the last inequality set $x=\log(M_1/M_2)\ge0$ and use $e^{\delta x}-1\ge\delta x\ge\delta(1-e^{-\beta x})$. The bracket is therefore nonpositive. In the other case reduce just $M_1$ to $\sum_{i\ge2}M_i$, still at least $M_2$. By (6) this decreases $M_1$ by at most $b_a$ and hence decreases $M_1^\beta$ by at most $b_a$, since the arguments are nonnegative integers. This also covers $M_2=0$.

Finally $F^\delta=\exp(O((\log u)^2/u))=1+o(1)$. Thus for all sufficiently large $n$, every such patch satisfies

$$
 \#\text{triangles in the patch}\ \le\ 2u\cdot\#\text{unpaired sides}. \tag{8}
$$

The use of a concave power close to one allows an entropy loss in the small-complex count without sacrificing a factor of $\log\log n$ in (8).

## 5. Cutting the diagram, not its image

In a reduced disc diagram or spherical diagram with $m$ triangles the dual adjacency graph of triangle occurrences is planar of maximum degree three. It has a partition into patches of at most $F$ vertices, cutting $O(m/\sqrt F)$ edges. Indeed apply the [Lipton–Tarjan planar separator theorem](https://doi.org/10.1137/0136016) to each part of size $s>F$, separating off $O(\sqrt s)$ singleton vertices and recursing on the remaining parts of sizes at most $2s/3$. One may ignore parallel edges when finding the separator. The cost of the step is $O(\sqrt s)$ cut edges by the degree bound. Charge $O(1/\sqrt s)$ to every vertex in the part; the charges along its chain sum to $O(1/\sqrt F)$ by geometric decay when read backwards.

Each cut edge adds two unpaired sides, so (8) gives, writing $b$ for the original perimeter,

$$
 m\le 2u\big(b+O(m/\sqrt F)\big),\qquad m\le 4ub \tag{9}
$$

for sufficiently large $n$. The argument includes singular planar disc diagrams: edges outside all faces, if any, only increase the length of the boundary walk. With $b=0$ it rules out every nonempty reduced spherical diagram. This is diagrammatic reducibility; see also [Corson and Trace, Theorem 2.4](https://doi.org/10.1017/S1446788700001865) for its consequences.

A triangular loop that is null-homotopic has a reduced disc diagram by [McCammond and Wise, Lemma 2.17](https://web.math.ucsb.edu/~mccammon/papers/fanladder.pdf#page=12). Since the boundary is a simple 3-cycle, there is no dangling tree and the union of triangle images is connected and contains the three boundary edges. More explicitly, the boundary walk visits three different vertices without retracing or repeating a vertex before returning, so is a Jordan curve in the plane of the diagram. The diagram fills its inside. By (9) there are at most $12u\le F$ triangles. Any edge of degree one in the image must account for at least one unpaired side by (6); thus $l\le3$. The image therefore belongs to the third count in §3. It involves at most $3f$ vertices, so our weight covers every possible choice of boundary. This proves Theorem 2.

## 6. Entropy of the closures

For the lower bound take $\varepsilon=1/4$ and a fixed small $c>0$. With probability bounded below by a positive constant the conclusions of Theorem 2 hold and the original number of faces lies between $c_1n^{5/2}$ and $c_2n^{5/2}$ for positive constants. Each such original set has probability at most $(c/\sqrt n)^{c_1n^{5/2}}$, giving $\exp(\Omega(n^{5/2}\log n))$ possible originals.

Choose one successful alteration for each of them. Given its resulting closure, the retained faces have at most $2^{C_\varepsilon n^{5/2}}$ possibilities and the removed faces at most $\exp(O_\varepsilon(n^2\log n))$. These losses are lower order in the logarithm. The retained set still has $\Theta(n^{5/2})$ faces. This proves the lower bound.

For the upper bound we use the double-pyramid argument of [T. Sós, Erdős and Brown, Theorem 3, pp. 223–224](https://renyi.hu/~sos/1973_On_The_Existence_of_Triangulated_Spheres_in_3_Graphs_and_Related_Problems.pdf#page=3). Take an inclusion-minimal family generating a given closure. For two distinct vertices $a,b$, form the common link graph, with edges $ij$ such that both $aij$ and $bij$ belong to the family. This graph is a forest: a simple cycle would give two cones glued along their common base, an embedded sphere, making any one of its faces redundant. If edge $ij$ has triangle degree $d_{ij}$ in the family and $N$ is the number of vertices, we get

$$
 \sum_{ij}\binom{d_{ij}}2\le N\binom N2.
$$

Cauchy–Schwarz gives $\sum d_{ij}=O(N^{5/2})$. Since there are $O(n^3)$ available triangles the desired upper bound follows. $\square$

The passage from kernels to isomorphism classes of **unmarked** finitely presented groups needs a separate marking construction; see [Vertex numbers and counting groups](vertex-numbers-and-counting-groups.md). No such reconstruction is used in Theorems 1 or 2.
