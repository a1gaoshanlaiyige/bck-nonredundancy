# Free abelian groups on sublinearly many vertices

*Research manuscript, 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

> **导读**　要证明一大批生成元两两交换，未必需要逐对画出交换方块。先在两组内各自交换，再把子立方体中的许多生成元相乘。某个三角形就能让两个这样的积交换。如果按合适的次序读这些三角形，在每一步两个积之间都只剩一对字母还不知道能不能交换，这一步恰好解决它。三角形可共用边，所以每条边平均能处理对数多个交换要求。压缩顶点时允许丢掉少量三角形；丢掉的要求交给更短的坐标块，最后从短到长倒着证明。

## 1. Result and context

Write $`v(G)`$ for the least number of vertices of a connected simplicial complex with fundamental group G. Logarithms in estimates may be taken in any fixed base greater than one.

**Theorem.** There is an absolute constant C such that for all $`r\ge1`$

```math
                    v(\mathbb Z^r)\le C\,r/\sqrt{\log(2+r)}.              \tag{1}
```

More generally, for a finitely generated abelian group G with finite torsion part T and minimum number of generators r,

```math
          v(G)\le C\left(1+\frac r{\sqrt{\log(2+r)}}
                                      +\sqrt{\log |T|}\right).            \tag{2}
```

The constructed complexes have complete graph and dimension at most two.

In [arXiv v1, p. 2](https://arxiv.org/pdf/2109.11952v1#page=2), Frick and Superdock conjectured that $`v(\mathbb Z^r)=\Omega(r)`$. In the [2025 journal version, p. 2, Question 1.2](https://refubium.fu-berlin.de/bitstream/handle/fub188/47261/AMC_3089.pdf?isAllowed=y&sequence=1#page=2), they ask whether the gap between $`\Omega(r^{3/4})`$ and $`O(r)`$ can be closed. If correct, (1) refutes the linear lower bound proposed in v1 and improves the published upper bound, but does not close the gap. The lower bound $`c r^{4/5}`$ and the elementary compression used here are in [Vertex numbers and counting groups, §§2, 4](vertex-numbers-and-counting-groups.md). We do not obtain the optimal exponent or a matching logarithmic bound. The proof also gives triangular presentations of $`\mathbb Z^r`$ with $`O(r^2/\log(2+r))`$ generators. There are still quadratically many triangle relations: what is saved is the number of edges supporting them.

We recall precisely the compression convention. Start with a graph on b anchor vertices. A marked oriented edge is a generator, its reverse gives the inverse, and all unmarked edges are trivial. A specified collection of triangles gives the relations obtained by reading the oriented boundaries. Supplement this with ordinary auxiliary generators and words of total expanded size s, counting one per generator and per word as well as each letter of each word. If each marked generator is used only a bounded number of times among the **supplementary words**, there is a simplicial realization on $`O(1+b+\sqrt s)`$ vertices. No incidence bound is required on the anchor triangles. In our application each marked generator occurs in just **one** supplementary word, equating it to an auxiliary letter.

This convention follows from the relative compression lemma just cited: put an apex over the graph and cone only the unmarked edges; its star is the spanning tree. Equivalently, extend the anchor data directly by the private paths and polygons of that lemma. To recall why compression works, split auxiliary letters of large incidence into copies joined by a chain of equality relations and subdivide long words by partial products. A private pair of triangles $`abp,bpq`$ copies a letter $`ab`$ onto $`pq`$ by marking $`bp,pq`$ but not $`ap,bq`$. Using a private copy for each occurrence, join the copies in each relation by trivial edges and cone the resulting polygon with just one trivial spoke, treating a word of length one by one triangle. The $`O(s)`$ new vertices have bounded degree; each anchor has degree $`O(b)`$. Assign distinct codes to anchors and use $`O(1+b+\sqrt s)`$ other codes for new vertices. Greedily forbid repetitions within distance two, previously used code pairs on edges, and codes already used $`1+b+\lceil\sqrt s\rceil`$ times. Only $`O(1+b+\sqrt s)`$ codes are forbidden at any assignment, because the vertex being assigned has bounded degree and each neighbouring code is incident to this many old pairs. The edge map is injective. Complete the graph on these codes and use a final apex and cones on all pairs except the marked ones, killing exactly the unmarked letters after contracting its star. All of this preserves the group, not necessarily the homotopy type.

## 2. One commutation per triangle

Suppose there are two lists of letters $`A_x,B_y`$ indexed by binary words of length d. Assume the A's commute among themselves and the B's commute among themselves. Do **not** assume cross-commutation. Write

```math
                  U(x,y)=\{i:x_i=1,\ y_i=0\}.
```

For each proper subset R of the d positions we describe a device. Set $`k=d-|R|`$. On R fix the A bits to one and B bits to zero. On the other k positions use the alphabet $`\{0,1,*\}`$, with a star allowing either bit. For any ternary word w on the k positions let $`A_w`$ denote the product of all A letters in this subcube, and similarly $`B_w`$, using the respective fixed bits on R. Define

```math
                              T_w=A_w B_w.
```

These $`3^k`$ products cost only $`O(3^k)`$ auxiliary symbols and letters in supplementary words. For each side use the original letter at a singleton, and at each nonsingleton multiply its two previously computed halves by splitting any one star. These definitions are valid in the group since each side commutes internally.

For a starred coordinate i of w, let $`w^0,w^1`$ denote its two resolutions at i. Consider the relation

```math
                              T_{w^0}T_{w^1}=T_w.                       \tag{3}
```

On expanding the products and cancelling the common end factors, (3) says exactly that $`B_{w^0}`$ commutes with $`A_{w^1}`$. The target pair $`(x,y)`$ for this relation uses $`x_i=1,y_i=0`$, agrees with every nonstarred coordinate of w, and has $`x_j=0,y_j=1`$ on every other star. In particular $`U(x,y)=R\cup\{i\}`$. These targets run without repetition through exactly the pairs with $`U(x,y)`$ obtained by adding one position to R. For a specified target and R one recovers i by set difference, and w by starring precisely the unequal bits outside R.

Order all pairs in the d-bit problem first by **decreasing** $`|U(x,y)|`$ and then by **increasing** Hamming distance. Every other cross pair between $`B_{w^0}`$ and $`A_{w^1}`$ occurs earlier in this order. Indeed it either has a further $`1,0`$ bit or, lacking any further such bit, must have replaced a $`0,1`$ by two equal bits. If all earlier pairs commute, (3) forces commutation of the target pair. To see this in a possibly nonabelian group, reorder the two products internally so that the two target letters are adjacent at the junction. Slide all known commuting factors past each other and cancel them. No linearization of commutators is being used.

Consequently any collection of relations (3), even for many different R, forces all its targets to commute **provided all untargeted pairs already commute**. The order is common to all R. Conversely if all pairs commute all the relations are identities.

## 3. A graph for the device

Use three vertex classes, each the set of binary k-tuples. In each position the three patterns

```math
                 (0,1,1),\quad(1,0,1),\quad(1,1,0)
```

are labelled $`0,1,*`$, respectively. Their projections to any two of the three classes are distinct. Thus for each w they specify three oriented edges, one of type $`2\to3`$, one $`3\to1`$ and one $`2\to1`$, by projecting the string of patterns to these pairs. There are $`3\cdot 3^k`$ different edges, all marked. Identify the three edge letters for w with $`T_w`$ by supplementary words, using one word per edge.

Use a triangle when exactly one position i has pattern $`(1,1,1)`$, and each remaining position has any of the three labelled patterns. In position i the projections on $`23,31,21`$ coincide respectively with those of labels $`0,1,*`$. In every other position all three edge labels are equal. Thus the boundary equation of this triangle, read as the path $`2\to3\to1`$ being equal to $`2\to1`$, is exactly (3). This gives $`k3^{k-1}`$ distinct triangles and all relations (3). The graph has maximum degree at most $`2^{k+1}`$. The supplementary definitions cost $`O(3^k)`$ regardless of k. We may delete any triangles, and any edges then not used, keeping the identifications of those edges that remain.

## 4. A small incomplete device on d bits

We prove the following uniform assertion. There are absolute constants $`d_0\ge2,C_0`$ and $`0<\epsilon<1/4`$ such that for every $`d\ge d_0`$ there is a graph with marked edges and triangles on

```math
                    \le C_0\,2^d/\sqrt d
```

vertices, in three classes, with supplementary cost at most $`C_0 4^d/d`$. Every marked edge has one supplementary identification. There is a set $`F_d`$ of **failed pairs** of size at most $`\epsilon 4^d`$. If its pairs already commute, the device forces the commutation of every pair. All supplementary letters can be eliminated by definitions and all remaining equations are automatic under full commutation.

Here is the proof, taking $`\epsilon=1/16`$. Choose independently each R with

```math
                   d/8\le |R|\le d-1
```

with probability $`C_1/d`$, for a sufficiently large absolute $`C_1`$, increasing $`d_0`$ as needed. For each choice put in a disjoint copy of the graph in §3. The expected sum of $`3^{d-|R|}`$ over the chosen sets is at most

```math
                  (C_1/d)\sum_{R\subseteq[d]}3^{d-|R|}
                         = C_1 4^d/d .                                \tag{4}
```

For a uniformly random pair $`(x,y)`$, the size of U has the binomial law with parameters $`d,1/4`$. The proportion with $`|U|<d/7`$ tends to zero by Chebyshev's inequality. All other pairs have at least $`d/7`$ eligible choices $`R=U\setminus\{i\}`$ for d large. Their probability of not being targeted is at most $`e^{-C_1/7}`$. Taking $`C_1`$ large and then $`d_0`$ large makes the expected proportion of untargeted pairs less than $`\epsilon/8`$. Markov's inequality for this proportion and (4) gives a choice with at most $`\epsilon 4^d/2`$ untargeted pairs and with sum in (4) at most $`4 C_1 4^d/d`$. For each targeted pair designate one witnessing triangle.

Independently label every vertex of these disjoint graphs uniformly in a palette of size

```math
                          M=\lceil C_2 2^d/\sqrt d\rceil
```

private to its class. Remove **all** edges whose ordered class pair and label pair coincide with those of another edge; remove their incident triangles. Any one edge has collision probability at most

```math
             \frac{12 C_1 4^d/d}{M^2}
                        +\frac{2^{2+7d/8}}M .                          \tag{5}
```

Indeed disjoint competing edges collide with probability $`M^{-2}`$, and an edge sharing one endpoint with probability $`M^{-1}`$; the degree bound in §3 applies with $`k\le7d/8`$. By first taking $`C_2`$ large and then increasing $`d_0`$, (5) is less than $`\epsilon/6`$. Thus some labelling loses at most $`\epsilon4^d/2`$ of the designated triangles by a union bound on their three sides and averaging over the labels.

Use the label classes as actual vertices. Surviving edges are injectively encoded and the triangles based on them have no duplications. Triangles not specified are not filled. Declare a pair failed if never targeted or if its designated witness was lost. The surviving relations suffice by the common order of §2, even if we ignore all other witnesses. The supplementary cost follows from (4). This proves the assertion.

## 5. Filling the losses without paying an extra logarithm

We first record how to use the **same shape** of device from §4 in L different contexts. The input letters may be shared, but the edge variables, the auxiliary product variables and their definitions are separate. For $`L\ge1`$ put $`h=\lceil\sqrt L\rceil`$, and assign the contexts distinct pairs $`(u,v)\in(\mathbb Z/h)^2`$. Enlarge each of the three vertex classes by taking its product with $`\mathbb Z/h`$. Give every vertex used in the context $`(u,v)`$ the extra coordinate

```math
                u,\qquad v,\qquad u+v
```

respectively in the three classes. Any two extra coordinates determine the pair, so the marked edges of the different contexts are disjoint. Use just the specified triangles; sharing vertices has no other effect on the formal presentation. This costs $`O(\sqrt L\,2^d/\sqrt d)`$ anchor vertices and $`O(L4^d/d)`$ supplementary size. No resources are used for $`L=0`$.

Now let S pairs of lists, each list of size $`2^m`$, require cross-commutation. Each list is internally commuting. We charge separately for these input letters and their internal commutations. The indices of a list have m bits. Use consecutive disjoint blocks of bits of lengths

```math
                  d_j=\lfloor m/2^j\rfloor,\qquad 1\le j\le J,
```

where J is the largest positive index with $`d_J\ge d_0`$; take $`m\ge2d_0`$. The remaining bits can be left unused. Fix one device as in §4, with its failed-pair set, for each block length.

At stage j, in each pair of lists, fix all bits outside block j in both indices. Require the two substrings in every earlier block i to form a pair in $`F_{d_i}`$; there are no requirements on the later blocks or unused bits. For each such fixing use one context on the j-th block. The number of contexts is

```math
          L_j=S4^{m-d_j}\prod_{i<j}\frac{|F_{d_i}|}{4^{d_i}}
                     \ \le\ S4^{m-d_j}\epsilon^{j-1}.                 \tag{6}
```

Apply the three-class construction at the start of this section separately at each stage, with disjoint anchor sets for the stages. Finally, for the pairs whose substrings fail in **every** block, use explicit individual commutator words in the supplement. There are at most $`S4^m\epsilon^J=O(S4^m/m)`$ such words, since $`2^J>m/(2d_0)`$ and $`\epsilon=1/16`$.

Read the implications backwards, starting with stage J. When stage j is reached, every pair that failed all the first j blocks has already been made commuting. Thus in each of its contexts all pairs in its own failed-pair set commute. By §4 this makes every pair that failed the first $`j-1`$ blocks commute. At the end all cross-commutations hold. Conversely, they imply all the triangle equations after the definitions are made. This proves an equivalence of relations on the original inputs, not merely an implication sufficient for a quotient.

By (6) the number of anchor vertices is bounded by an absolute constant times

```math
       \sqrt S\,2^m\sum_{j=1}^J \frac{\epsilon^{(j-1)/2}}{\sqrt{d_j}}
                   = O\left(\frac{\sqrt S\,2^m}{\sqrt m}\right) .       \tag{7}
```

Indeed $`d_j\ge m/2^{j+1}`$, so the upper comparison is geometric with ratio $`\sqrt{2\epsilon}`$. Similarly the supplementary size, including the final individual commutators, is $`O(S4^m/m)`$.

## 6. The full group

Choose the least positive m with $`m2^m\ge r`$. For large r we have $`m\sim\log_2 r`$ and $`r\le m2^m\le4r`$. Use m lists of $`2^m`$ letters each, taking the first r letters in the concatenation as the generators from an invariant factor presentation of G, and setting all surplus letters to the identity. The letters here are ordinary supplementary generators, not marked anchor edges. Impose all commutations **within** each list by the individual commutators, at total supplementary cost $`O(m4^m)`$.

Apply §5 to the $`S=\binom m2`$ unordered pairs of these lists, putting the earlier list first in each pair. This gives

```math
              b=O(\sqrt m\,2^m),\qquad
              s=O(m4^m)
```

including the within-list cost. Impose the finite orders by binary powering: use successive squarings and multiply the powers indexed by the set bits, then equate the result to the identity. This increases s by $`O(r+\log |T|)`$. All extra letters for powers, subcubes and edges have defining words in the original letters, by successive substitution. The two directions proved above show that the remaining relations say exactly that all original letters commute and have the imposed orders, with the surplus letters trivial. In particular the group is G.

Every marked edge occurs only in its single supplementary identification. Apply the compression of §1 once to the whole construction. This gives

```math
        O\left(1+b+\sqrt s\right)
          =O\left(1+\frac r{\sqrt{\log(2+r)}}+\sqrt{\log|T|}\right)
```

vertices. For bounded r use the ordinary commutator and binary powering presentation directly with §1. This proves (2), and (1) follows by taking T trivial. The triangular presentation assertion follows by contracting a spanning tree and using one generator for each remaining edge. $`\square`$

**Effectivity.** The construction can also be made deterministic in time polynomial in $`r+\log(2+|T|)`$, given the invariant factors. For instance in §4 take integer $`C_1,C_2`$ sufficiently large, say $`256,4096`$, with $`d_0=4096`$; the estimates there hold since the Chebyshev bound for the lower tail is $` (3/16)(28/3)^2/d`$. Choose the subsets one at a time by conditional expectations, minimizing the expected sum of the two costs divided by their respective target bounds $`\epsilon 4^d/2`$ and $`4C_1 4^d/d`$. This sum starts below one; untargeted probabilities are just products of the remaining failure probabilities, or zero for pairs already targeted. Then choose vertex labels by conditional expectations for the sum, over designated triangles and their sides, of the numbers of other edges colliding with the side. This overcounts the lost triangles, and its initial expectation obeys the very same bound from (5). Each summand uses at most four vertex labels. All the conditional expectations can be evaluated with rational arithmetic; the enumerated sets and bit lengths are polynomial in $`2^d`$. The clipping of constants for small r has no effect on the polynomial time assertion.
