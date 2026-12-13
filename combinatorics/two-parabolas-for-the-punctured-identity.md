# Two parabolas for the punctured identity
## A five-quarters construction and a sharp bound for complete links

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　把三阶排列阵右下角的 1 擦掉，要求每条约束都能单独取到这个缺角的单位阵。两条抛物线放进同一个三维空间，共用二次项的坐标，便能用约 $`4q^4`$ 个变量列出 $`q^5`$ 条这样的约束。一般下界从 $`6/5`$ 次升到 $`5/4`$ 次，加一枚开关后从 $`11/5`$ 次升到 $`9/4`$ 次。为什么只用三个坐标？一个三步路的单射说明，在每个拐角都恰好补成一格的模型里，连首项常数也不能再改进。完整链接是这个上界的假设，不是一般实例的性质。

## 1. Predicates and bounds

Let Q consist of the six permutation matrices of order three, read in row order after deleting the bottom right entry. Put

```math
         \pi=10001000,\qquad P=Q\setminus\{\pi\},\qquad
           R=(P\times\{0\})\cup(Q\times\{1\}).
```

A relative non-redundant list for $`P\mid Q`$ on n Boolean variables consists of ordered eight-tuples of these variables. Each tuple must have a **private witness**: an assignment giving it the word $`\pi`$ while giving every other tuple a word in P. For an ordinary predicate a private witness need only violate the chosen tuple and satisfy all the others. Denote the respective maximum list lengths by $`\operatorname{NRD}(P\mid Q,n)`$ and $`\operatorname{NRD}(R,n)`$, and similarly for other predicates.

These are $`P_1,Q_1,R_1`$ of [Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, §5.2](https://arxiv.org/pdf/2610.38664v1#page=20). Their Proposition 5.4 and Theorem 5.5 report lower exponents $`6/5`$ and $`11/5`$, drawing on [Brakensiek, Guruswami, Jansen, Lagerkvist and Wahlström, Theorem 22](https://arxiv.org/pdf/2605.19055#page=16).

**Theorem 1.** For every odd prime power q,

```math
               \operatorname{NRD}(P\mid Q,4q^4+4q^3)\ge q^5 .
                                                                  \tag{1}
```

In particular as n tends to infinity,

```math
 \begin{split}
 \operatorname{NRD}(P\mid Q,n)&\ge (1-o(1))(n/4)^{5/4},\\
 \operatorname{NRD}(R,n)&\ge (1-o(1))\frac{4n}{9}
                                         \left(\frac{5n}{36}\right)^{5/4}.
 \end{split}                                                       \tag{2}
```

The first bound also holds for ordinary P. The construction works with a separate class of variables at each position.

By symmetry the relative bound applies whenever the erased bit is a **one** in the target permutation. One may then erase further positions if the target still differs from all five other projected words: just project the list and all its witness tests. This does not address erasing only a zero, or keeping all nine bits. The two exponents in (2) are **lower** bounds. The matching upper bound in §5 concerns only a specified subclass; for general lists compare the upper bounds in [Two visible entries](two-visible-entries-of-a-punctured-permutation.md).

## 2. Which squares admit private witnesses?

Take a simple graph with vertex classes $`X,A,Y,B`$, edges allowed only between consecutive classes in this cyclic order. Call the $`XA,YB`$ edges horizontal and the $`XB,YA`$ edges vertical. Use a set of squares $`(x,a,y,b)`$, one vertex from each class, with all four sides in the graph. Retain only edges occurring in the selected squares. Give each vertex and each edge its own bit. The tuple of a square is

```math
                     \begin{pmatrix}
                       x & a & xa\\
                       b & y & by\\
                       xb& ay& *
                     \end{pmatrix},                                \tag{3}
```

where two letters together denote the **edge variable**, not multiplication.

On a witness for the relative problem every edge variable is one minus the sum of its two endpoint bits. The vertices with bit one are therefore independent in the graph. Conversely for any independent set of vertices this rule gives words of Q on all squares **if and only if** the set meets every square. Indeed, no two adjacent corners can be selected, and a square hit at one corner or two opposite corners extends uniquely to a permutation. Its bottom right bit is respectively zero or one. With no selected corner the last row already has two ones. The target is obtained exactly when x and y are both selected.

Here is a sufficient condition for the relative problem. For every selected square with opposite vertices x,y, require:

* No other selected square has the same x and y.
* If both A and B vertices of another square belong to the union $`N(x)\cup N(y)`$ of the two neighbourhoods, that square contains x or y.

Indeed choose just x,y in their two classes and take **all** vertices in the other two classes outside $`N(x)\cup N(y)`$. This is independent, it meets every square by the second condition, and the first condition makes the witness private.

Call the links **complete** if any two incident edges of different directions occur together in exactly one selected square. In this case the two conditions are necessary as well. The first is always necessary by the target rule. To see the second, fix a witness at x,y. Any vertex $`x'\ne x`$ sharing a neighbour with y lies with y on some square by completeness. Thus $`x'`$ must have bit zero. Likewise any $`y'\ne y`$ sharing a neighbour with x has bit zero. If a square avoids x,y but both its other vertices lie in $`N(x)\cup N(y)`$, those other vertices have bit zero. When one is adjacent to x and the other to y, the shared-neighbour argument forces $`x',y'`$ both zero, an impossibility. We record why the two remaining cases cannot even occur.

**Opposite-pair uniqueness.** In a complete-link system with private witnesses a pair $`a,b`$ occurs in at most one square. In fact, if $`(x,a,y,b)`$ and $`(x',a,y',b)`$ occur, the path $`x,a,y'`$ extends to a square, as does $`x,b,y'`$. By uniqueness of the $`X,Y`$ pair they give the same square. The corner at x in this square forces $`y'=y`$ by completeness, and the corner at y then forces $`x'=x`$.

If both A and B vertices are adjacent to x, their two edges at x already give a square. Thus there can be no square containing this pair and avoiding x. The same applies to y. Thus the witness criterion is an equivalence under completeness. Only the mixed case of the necessity will be needed for the upper bound.

## 3. Sharing the quadratic coordinate

Take four disjoint copies of a finite abelian group G. For two nonempty sets $`H,V\subseteq G`$ select all squares

```math
           (g,\ g+h,\ g+h+v,\ g+v)
                \quad(g\in G,\ h\in H,\ v\in V).                   \tag{4}
```

Every corner has exactly one completion: its two incident edges determine h and v. We give a useful exact test for this family. In the following maps the ordered pair in a difference is required to have distinct elements:

```math
 \begin{array}{ll}
          (h,v)\mapsto h+v,\\
          (h_1,h_2,v)\mapsto h_1-h_2+v, & h_1\ne h_2,\\
          (v_1,v_2,h)\mapsto v_1-v_2+h, & v_1\ne v_2 .
 \end{array}                                                       \tag{5}
```

**Lemma 2.** If all three maps in (5) are injective then (4) admits relative private witnesses. Conversely existence of the witnesses implies all three injections.

**Proof of sufficiency.** The first map gives uniqueness of the $`X,Y`$ pair. It also gives injectivity of $`(h,v)\mapsto h-v`$ by moving terms across the equality. Consequently the $`A,B`$ pair is unique too: their difference gives h and v and either vertex then gives g. In checking the second condition of §2, if both vertices are adjacent to x they form a corner at x, so the square must contain x, and similarly for y.

It remains to handle one neighbour of each. Fix a target $`(g,g+h_0,g+h_0+v_0,g+v_0)`$. Write $`a',b',h',v'`$ for the A and B vertices and the directions of a competing square. Suppose

```math
             a'=g+h_1,\qquad b'=g+h_0+v_0-h_2 .
```

Thus $`a'-b'=h'-v'`$ gives

```math
                        h_1-h_0+v'=h'-h_2+v_0 .
```

If either difference is zero, the first injection forces both differences zero and $`v'=v_0`$; hence the competing square contains y. Otherwise the second injection gives $`h_1=h'`$, $`h_0=h_2`$, $`v'=v_0`$, so it contains x. Interchange the roles of the directions and of the A and B classes for the other mixed case. This proves sufficiency. Necessity follows from the three-step injection in §5; no part of the construction uses that converse. $`\square`$

In particular use $`G=\mathbb F_q^3`$, q odd, and

```math
          H=\{(r,r^2,0):r\in\mathbb F_q\},\qquad
          V=\{(0,s^2,s):s\in\mathbb F_q\}.                          \tag{6}
```

The sum reveals r and s in its first and last coordinates. In the second map of (5), read s from the last coordinate and subtract the corresponding v. The first coordinate of the remainder gives $`r_1-r_2\ne0`$; the second divided by the first gives $`r_1+r_2`$, recovering the ordered pair. The third map is symmetric. Two disjoint coordinate planes for the parabolas would work but would waste a dimension. It is the **difference** of two points on one parabola that must be decoded together with just a **point** on the other.

## 4. Counts and the switch

There are $`q^3`$ choices for g and q for each direction, hence $`q^5`$ distinct squares. Each vertex class has $`q^3`$ variables. Each of the four side classes uses $`q^4`$ variables: the vertex at one prescribed end and the direction parameter determine the edge. This proves (1). For the first inequality of (2), take the largest odd prime q with $`4q^4+4q^3\le n`$; by the prime number theorem $`q\sim(n/4)^{1/4}`$. Unused variables may be added.

For R take $`\lfloor4n/9\rfloor`$ new switch variables and use the construction on the remaining variables. Pair each tuple with every switch. For a chosen pair take the private witness for the tuple and put zero at the chosen switch and one at every other switch. The chosen pair is the only violation, proving the second bound in (2). The same argument shows that with unit input weights no proper reweighted sublist can preserve all violation costs within relative error strictly less than one, since a deleted pair has its private witness.

## 5. A three-step injection

**Lemma 3.** In a square system of §2 with complete links and relative private witnesses, the three-step paths

```math
                    a'\longrightarrow x\longrightarrow a
                       \longrightarrow y,\qquad a'\ne a,           \tag{7}
```

have distinct ordered pairs of endpoints. Reflection and transposition give the corresponding variants.

**Proof.** The last two edges give a square $`(x,a,y,b)`$. Suppose that a second path with the same endpoints gives $`(x_1,a_1,y,b_1)`$. If $`x_1=x`$, uniqueness of the $`X,Y`$ pair gives equality of the paths. Otherwise complete the two edges from $`x_1`$ to $`a'`$ and $`b_1`$, obtaining a square $`(x_1,a',y_1,b_1)`$. It has $`y_1\ne y`$, since $`a'\ne a_1`$ and the pair $`x_1,y`$ already has its square. But $`a'`$ is adjacent to x and $`b_1`$ to y. This violates the mixed case of §2 for the first square. $`\square`$

In (4) the displacement in (7) is $`h-h'+v`$; fixing its starting point, every such triple occurs in a path and the path determines the triple. Transposing gives the last map of (5). The first map is necessary by the $`X,Y`$ pair condition, completing the proof of Lemma 2.

**Theorem 4.** In the complete-link model of §2, with n variables in all, the maximum size of a relative non-redundant list is

```math
                              (1+o(1))(n/4)^{5/4}.
```

Here the budget allows at most n vertices and edges **combined**, with no sharing of bits between different vertices or different edges.

**Proof.** Write $`e_{XA},e_{AY},e_{YB},e_{BX}`$ for the side-class sizes and $`e\le n`$ for their sum. Use $`d_H,d_V`$ for the horizontal and vertical degrees and t for the number of squares. The vertical degree agrees at the two ends of any horizontal edge: count the squares on that edge by either end. Similarly the horizontal degree is preserved across vertical edges.

Weight an endpoint pair in (7) by $`d_V(a')d_H(y)`$. Summing over all pairs bounds the sum over paths by Lemma 3, so

```math
           \sum_{(x,a,y,b)}(d_H(x)-1)d_V(x)d_H(y)
                          \le e_{AY}e_{YB}.                          \tag{8}
```

By completeness every vertex lies on exactly the product of its two degrees in squares. Thus, with the same indexing,

```math
           \sum\frac1{d_H(x)}=e_{BX},\qquad
           \sum\frac1{d_V(x)}=e_{XA},\qquad
           \sum\frac1{d_H(y)}=e_{AY}.                                \tag{9}
```

Ignore isolated vertices.

It suffices to work along sequences with $`t/e\to\infty`$, since $`t=O(e)`$ contributes $`o(n^{5/4})`$. Omit from (8) squares with $`d_H(x)<\sqrt{t/e}`$. By (9) at most $`\sqrt{te}=o(t)`$ are omitted. On the rest the subtraction of one costs a relative $`o(1)`$. Apply Hölder to the product of the fourth roots of the summands in (8) without that subtraction and the three sums in (9). Each such product is one. We obtain

```math
                      (1-o(1))t^4
                       \le e_{XA}e_{AY}e_{YB}e_{BX}\, e_{AY}.
```

Swapping the two X,Y classes or the two A,B classes, and interchanging directions where needed, keeps the target rule unchanged. We can therefore put the smallest edge count in the repeated position. By the arithmetic-geometric mean inequality the right hand side is at most $`(e/4)^5`$. With §4 this proves Theorem 4. $`\square`$

Complete links were used to force zeros at the competing vertices in §2, to close the corner in Lemma 3, and for both degree identities. A general punctured list need not have complete links and need not even use a separate bit per side. No converse reduction to this model is assumed.
