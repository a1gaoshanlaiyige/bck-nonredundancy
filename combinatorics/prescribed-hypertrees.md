# Rational hypertrees with prescribed homology, and small models of presentation complexes

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

**中文导读。** 指定有限阿贝尔群 $G$，仅要它出现在同调的扭部分，和要求整个复形有理无同调、唯一非零的约化整同调恰等于 $G$，这两件事并不相同。这里给出后一个问题的构造：固定 $d\ge2$，只需 $O_d((\log |G|)^{1/d})$ 个顶点（$|G|>1$）。方法是在给顶点压缩编号之前就选好哪些面代表生成元，并用一个锥消去**所有其他面**。二维时还保留关系词的次序，因而给任意有限表示复形一个平方根规模的同伦模型。

## 1. Results

A rational $d$-hypertree here is a $d$-dimensional simplicial complex with complete $(d-1)$-skeleton and zero reduced rational homology.

**Theorem 1.** For each fixed $d\ge2$ and each nontrivial finite abelian group $G$, there is a rational $d$-hypertree $X$ on at most
$$
                          C_d(\log |G|)^{1/d}
$$
vertices with $\widetilde H_{d-1}(X;\mathbb Z)\cong G$ and no other nonzero reduced integral homology. In fact, for $G=\bigoplus_i\mathbb Z/m_i$ with $m_i\ge2$, one can prescribe the homotopy type
$$
                  \bigvee_i\left(S^{d-1}\cup_{m_i}e^d\right).         \tag{1}
$$
Here the attachment has degree $m_i$. In dimension two the fundamental group in (1) is the **free product** of the cyclic factors, not in general their direct product.

This gives the exact-group conclusion asked for in [N, Question 2, p. 22]. Newman's Theorem 1 prescribes the torsion subgroup at this vertex scale without requiring rational acyclicity. His Corollary 2 imposes rational acyclicity but guarantees a subgroup, rather than equality. The distinction matters: filling faces to kill free homology can enlarge the torsion group. Our construction chooses an integral basis for the part to be killed before filling faces. The trivial group can of course be treated by a simplex if $\log |G|$ in the bound is replaced by $\log(2|G|)$.

There is also a statement in which the group need not be abelian and the relations need not give a square matrix. For a finite presentation with $g$ generators and $r$ relators $w_i$, put
$$
                          s=1+g+r+\sum_i |w_i|,
$$
where lengths count letters, expanding powers.

**Theorem 2.** The usual one-vertex presentation complex is homotopy equivalent to a simplicial complex of dimension at most two with complete graph and at most $C\sqrt s$ vertices. More generally, its $(d-2)$-fold reduced suspension has a model with complete $(d-1)$-skeleton, dimension at most $d$ and at most $C_d s^{1/d}$ vertices. In these models every $(d-1)$-face not containing one distinguished vertex belongs to at most three $d$-faces.

The constructions take deterministic polynomial time for fixed $d$, given the cyclic orders in binary for Theorem 1 or the expanded presentation for Theorem 2. The exponent in Theorem 1 is optimal even without rational acyclicity; see §6.

## 2. Short relations with bounded incidence

We use only substitutions that preserve the homotopy type of a presentation complex. One can introduce a generator $y$ together with a defining relator $y=W$ on the previous generators, replacing occurrences of $W$ in other attaching words by $y$ (and likewise for inverses). Indeed first attach the new loop and its defining disc, a homotopy equivalence: the disc retracts across the new arc to the old path. Homotope the other attaching maps in this enlarged space, using the defining disc. This preserves the resulting homotopy type. Equivalently, in reversing the substitution, first homotope all other attaching maps off $y$ and then collapse the defining pair.

Using partial products, break the relations into words of length at most three. Next, for a generator used $a\ge1$ times, make $a$ copies, one per occurrence, identifying consecutive copies by binary defining relations. Keep an unused generator unchanged. There are now $O(s)$ generators and relators. Each generator occurs at most three times, and no relator contains the same generator twice, even with different signs. These operations preserve the difference between the numbers of generators and relators. An empty relator means an attached sphere and will be retained.

## 3. A routing of the presentations

Fix $d\ge2$. Use $d+1$ disjoint sets of formal symbols, one for each position in a word of length $d+1$. Such a word represents a transversal $d$-simplex, also called a site. Its **port $j$** is the $(d-1)$-face formed by omitting position $j$. We specify a set of retained ports. The plan is that one retained port represents one generator, and the retained ports on each site give one relator, with positive letters in their position order. In dimension two this order is cyclic. For larger $d$ only the signed multiplicities matter. All other faces on the sites will be collapsed in §5.

For each relator put down an initial site with private symbols. Assign its letters in order to ports $1,2,\ldots,|w_i|$. For each generator $x$ take a private tuple $F_x$ of symbols in positions $2,\ldots,d+1$, and retain this $(d-1)$-face. For each occurrence of $x^{\pm1}$ make a separate terminal site carrying $F_x$ and a fresh symbol in position one.

For an occurrence in port $j$ of an initial site $P$, connect $P$ to its terminal site by a path of sites. In each step replace one symbol. Start by changing position $j$, change all positions in some order, and end on a position **other than one**. Such an order exists since $d+1\ge3$. In the ordinary path each position changes directly to its terminal symbol. To reverse the parity of the path length, instead change the first position to a private temporary symbol, change the second position, return to the first position and give it its terminal symbol, then finish the remaining positions in their original order. Choose the length $\ell=d+1$ or $d+2$ so it is even for $x$ and odd for $x^{-1}$.

Retain the common port of the two sites at each step. Thus the first common port is the assigned port $j$ of $P$. At the terminal site the incoming port is distinct from its retained port $F_x$. Every added site is to give one binary relation.

**Incidence check.** All sites are distinct. The only common ports are those at successive steps and the common $F_x$ at terminals associated with $x$.

* Along one path, sites two or more steps apart differ in at least two positions: adjacent changes use distinct positions, and a changed position never returns to its starting symbol.
* Two paths departing a common initial site go to different generators. Once both paths have begun, the union of their changed positions contains both starting positions. At every position in that union the symbols differ, since the sites use disjoint temporary and final symbols.
* Two paths for the same generator start at different initial sites. They always differ in position one. Agreement on all other positions requires that both have obtained every terminal symbol there. Because the final change is outside position one this happens only at the two terminals.
* Paths with neither endpoint label in common have disjoint symbols. An initial site has no additional incidences, and an unused $F_x$ is private.

In particular a site on the path after $P$ has exactly two retained ports, including the last site, and $P$ has exactly its assigned retained ports. Distinct steps along a path cannot retain the same port since that would also give a nonconsecutive coincidence. Each symbol occurs only $O_d(1)$ times, by §2 and the bounded path lengths.

Formally take one generator for each retained face, and one relator for each site reading only its retained faces. Along a path, the binary relations are
$$
                  y_1y_2=1,\quad\ldots,\quad
                  y_{\ell-1}y_\ell=1,\qquad y_\ell x=1,
$$
up to cyclic rotations. Eliminating these $\ell$ defining pairs replaces the first port $y_1$ by $x$ or $x^{-1}$ exactly as prescribed. Thus in dimension two the formal presentation has the required homotopy type by §2. In every dimension the exponent-sum vectors are those of this same presentation. Importantly there are no leftover binary cycles.

## 4. Compressing the symbols

We include the elementary compression argument to control **all** port coincidences, including those on the faces that will not be retained. The general idea of compressing a bounded-degree complex by distinguishing face patterns is also used in [N].

Let $\mathcal F$ consist of all distinct formal ports of the sites and any unused $F_x$. These are sets of $d$ vertices; the maximum vertex degree $D$ is bounded in terms of $d$, and $|\mathcal F|=O_d(s)$. We show how to relabel each part with $O_d(s^{1/d})$ symbols so that distinct members of $\mathcal F$ have distinct images.

First use a bounded number of preliminary colours in each part. Require two distinct symbols in the same part to have different colours whenever they lie in two intersecting members of $\mathcal F$. The constraint graph has bounded degree, so greedy colouring suffices. Distinct intersecting members will therefore remain different, whatever additional labels we assign. Members missing different positions are automatically distinguished by the parts.

Put $M=\lceil s^{1/d}\rceil$. Assign one additional label from $[CM]$ to each symbol in turn, with $C$ sufficiently large and integral. Use the pair of colour and label as the final symbol. For each set of $a<d$ positions, maintain the bound
$$
              C_a M^{d-a}                                                   \tag{2}
$$
on the number of members of $\mathcal F$ already labelled on these positions and taking a particular tuple there. The empty tuple bound holds for some $C_0$. When labelling one symbol, at most $D2^d$ choices of member and subset become newly testable. For $1\le a<d$ the number of choices of label at which the old count is greater than $C_aM^{d-a}-D$ is at most $2C_{a-1} M/C_a$, if $C_a\ge2D$. This follows by summing the old counts over the possible labels and applying (2) on the other $a-1$ positions. For $a=d$ forbid every label that would produce a previously completed port. At most $C_{d-1}M$ labels are forbidden for each such test. There is no collision between two newly completed ports since they intersect in the symbol under consideration and were separated by the preliminary colours. Taking fixed $C_a\ge2D$ for $a\ge1$ and then $C$ larger than the sum of the indicated constant multiples suffices.

This greedy rule is deterministic and polynomial. The sites also remain distinct, since their lists of ports do. One may add unused labels to each part so it has at least two symbols.

## 5. Filling the skeleton without changing the presentation

Let $V$ be the disjoint union of the compressed parts, and $\mathcal R$ the set of retained faces after compression. Form a subcomplex $A$ on $V$ consisting of the entire $(d-2)$-skeleton and all $(d-1)$-faces **except** those in $\mathcal R$. Introduce a vertex $o$. Take the cone $o*A$, adjoin the missing faces $\mathcal R$ and all the $d$-simplices specified by the sites. This is a simplicial complex $X$ with the full $(d-1)$-skeleton on $V\cup\{o\}$. All nonretained $(d-1)$-faces on $V$ occur in one cone simplex and at most one site, whereas the retained ones occur in at most three sites, by §3.

The cone is a nonempty contractible subcomplex, so collapsing it to a point is a homotopy equivalence. The quotient has one $(d-1)$-sphere per retained face and one $d$-cell per site. Orient each transversal site by position order and orient the retained face missing position $j$ by $(-1)^{j-1}$ times its position order. Each surviving incidence then has degree $+1$. In dimension two, traverse the triangle from position two to three, three to one, then one to two. These are precisely the ports in order $1,2,3$ with the chosen orientations. Deleting the collapsed letters gives the formal attaching word of §3, **not merely its abelianization**.

For $d\ge3$ a map of $S^{d-1}$ into a wedge of $(d-1)$-spheres is classified up to based homotopy by its degree vector, by the Hurewicz theorem. These vectors are exactly those obtained by suspending the formal attaching words $d-2$ times. Equivalently, suspend the homotopy cofiber of the map from the wedge of relator circles to the wedge of generator circles; reduced suspension preserves this homotopy cofiber. This identifies the quotient up to homotopy with the asserted suspension. This proves Theorem 2.

Here is also the integral reason why no extra torsion is introduced. Restrict $(d-1)$-cycles on the full skeleton to their coefficients on the $d$-element subsets of $V$. This is an integral isomorphism: the formal cone boundaries $\partial(o*S)$ map to signed unit vectors, and a cycle supported wholly on faces containing $o$ must vanish, as seen by deleting $o$ in its boundary. The included cone simplices therefore eliminate independent integral basis vectors. The remaining boundary matrix has precisely the retained faces as rows and the sites as columns. Each binary elimination above is an integral unit pivot in that matrix.

## 6. Cyclic factors and sharpness

For an integer $m\ge2$, start with one loop $x$ and relation $x^m=1$. Use binary powering to introduce successive generators for the powers $x^{2^j}$ by defining relations of length three. The final relation is the product of those powers selected by the binary digits of $m$. This has total presentation size $O(\log m)$ and preserves the homotopy type by §2. Take the disjoint generator lists and relators for all the $m_i$ with one common basepoint. The size is $O(\sum_i\log m_i)=O(\log|G|)$. Theorem 2 gives (1). The cellular boundary in (1) is the diagonal matrix of the $m_i$, proving Theorem 1.

Conversely if a simplicial complex on $n$ vertices has torsion group of order $h$ in degree $d-1$, let $b$ be the rank of its integral $d$-boundary matrix. Its cokernel has the same torsion, since the next boundary has free image. Smith normal form makes $h$ the greatest common divisor of the nonzero $b$-rowed minors, and Hadamard gives
$$
                  h\le(d+1)^{b/2}\le(d+1)^{\binom nd/2}.                \tag{3}
$$
For a trivial group use the empty minor if necessary. Thus even the prescribed-torsion problem needs $\Omega_d((\log h)^{1/d})$ vertices, as in [N].

A consequence in dimension two concerns the Karoubi–Weibel complexity $\mathrm{KW}(\Gamma)$, equivalently the minimum number of vertices of a simplicial complex with fundamental group $\Gamma$ [BM, Theorem 1.2]. We obtain
$$
                     \mathrm{KW}(\mathbb Z/m)=\Theta(\sqrt{\log m}).
$$
The upper bound follows from (1), the lower from (3) and abelianization. For comparison [BM, Corollary 3.14] gives the upper estimate $4\log_2 m+4$. For an abelian group of order $h>1$ with $a$ cyclic factors one can include all pairwise commutators of the original $a$ loops before applying the construction. This gives
$$
              c\sqrt{\log h}\le\mathrm{KW}(G)\le C(\sqrt{\log h}+a)
$$
without identifying the optimal dependence on $a$.

More generally any connected finite simplicial complex of dimension at most two with $s$ nonempty simplices admits a homotopy equivalent simplicial model on $O(\sqrt{s})$ vertices: contract a spanning tree and use the resulting generators and triangular words in Theorem 2.

## References

* [N] Andrew Newman, [*Small simplicial complexes with prescribed torsion in homology*](https://arxiv.org/pdf/1707.09271), Theorem 1 and [Corollary 2 and Question 2, pp. 21–22](https://arxiv.org/pdf/1707.09271#page=21).
* [BM] Ivan Babenko and Thiziri Moulla, [*The Karoubi–Weibel complexity for groups*](https://arxiv.org/pdf/2111.00852), Theorem 1.2 and [Corollaries 3.14 and 3.16, pp. 20–21](https://arxiv.org/pdf/2111.00852#page=20).
