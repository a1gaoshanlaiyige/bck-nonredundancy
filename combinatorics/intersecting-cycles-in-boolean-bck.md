# Intersecting cycles in Boolean BCK

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　九位布尔 BCK 的难点不是找到一个圈，而是两个不同的圈撞在一起。本文先数这种碰撞：有的两圈并集只占六格。若抹去的两格在同一行，用一条长二路径上的见证排除同一星形内的全部其他路径；若两格分属不同行列，用两条过中心格的直线同时计邻点数与秩。所得指数是 $`8/5`$。再对方阵上的实流取高次阈值，凡两大圈不同时出现，阈值几乎总是一个真正的符号流。按支撑剪枝把这两件事合起来，得到全九位不可删数的上界 $`n^{16/13+o(1)}`$。这次估计用的是对全部其他约束有效的见证，不把指数直接搬给有序链。

## 1. Statement

BoolBCK accepts all three-by-three permutation matrices other than the identity. A clause specifies an ordered list of nine Boolean variables, which may repeat. Write NRD for the greatest number of clauses on n variables such that each has a witness falsifying that clause and satisfying every other clause.

**Theorem 1.** For BoolBCK, and indeed with any subset of the permutation matrices as the accepting set,

```math
                         \operatorname{NRD}(n)\le n^{16/13+o(1)}.
                         \tag{1}
```

Here $`16/13=1.230769\ldots`$. We give a projection principle explaining the exponent: a bound $`N^{\alpha+o(1)}`$ on seven positions and on two full lines of the same direction yields an exponent $`2\alpha/(1+\alpha)`$ on nine.

[Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, Theorem 1.2](https://arxiv.org/pdf/2610.38664v1#page=3) give $`O(n^{3/2}\log^{5/2} n)`$. The separate [growing-core argument](boolean-bck-by-growing-cores.md) gives $`O(n^{4/3})`$ even for ordered chains. The result here improves the exponent for ordinary non-redundancy. It does not give the sharp order. We develop the small-support method of [Independent triangle areas](independent-triangle-areas.md), with different local equations and no heat iteration. The proof is included below.

A witness may falsify its own clause by producing a non-permutation. This happens on at most $`n+1`$ clauses: choose a row or column whose sum is wrong at its witness and use the affine form given by the sum minus one. These forms are independent by evaluation on the witnesses. Split the rest into at most six sublists by the forbidden permutation produced. Fix one such list, whose target permutation will be denoted by $`\pi`$. Make separate copies of each variable by position, so positions have disjoint label sets, with at most $`9n`$ labels in all. Thus:

* each witness gives a permutation on the whole list;
* it gives $`\pi`$ exactly at its own clause.

These properties pass to any sublist. We work with them from now on.

A useful identity on permutations is

```math
              1_\pi=\pm X_r X_s+\text{an affine form in the entries},
                       \quad r,s\text{ in distinct rows and columns}.      \tag{2}
```

The product detects one permutation. The annihilator of the entries as functions on all six permutations consists of multiples of the sign character: values at the two permutations using a given entry must be opposite, and these pairs join every even permutation to every odd one. Choose the sign of the product to cancel this annihilator. This proves (2). If two entries are erased, all affine terms are still affine in the seven remaining entries, by the row and column equations.

## 2. Two missing entries

**Lemma 2.** If in a list as above the labels used on seven fixed positions (or just on two full rows or two full columns) number at most N, the list has size $`O(N^{8/5}\log^{4/5}(2N))`$, irrespective of the labels on the other two positions.

For this proof replace every retained label by its **column**, the vector of bits that its variable takes on the list of witnesses. Merge identical columns within each position. Products of columns below are coordinatewise. The column of the target indicator on a clause is a unit vector, and these vectors are independent. In particular their span is bounded by the dimensions of any spaces used to represent them. In (2) the total affine space used costs at most $`N+1`$.

We use the following matching observation. In the collection of distinct column triples on a full row or column of the matrix, an entry column z has degree d if it occurs in d distinct triples. Since the three columns sum to the vector of ones, the other two columns then run over a matching of size d. For each $`D\ge1`$,

```math
 \dim\operatorname{span}\{z:\deg z\ge D\}
               \ \ll\ 1+N\log(2N)/D.                               \tag{3}
```

Indeed select linearly independent vectors $`z-\mathbf1`$ from the family. On vertices given by the other two position classes put values minus the column and plus the column, respectively. From each selected z draw its matching, so every edge difference in this order is $`z-\mathbf1`$. There are $`O(N\log(2N))`$ edges: if any remain, split the vertex set by a linear functional taking value one on a selected difference present and zero on all other selected differences, cutting its real values at a point strictly between the two values on one such edge. Only the edges of that matching can cross, so the number cut is at most the size of the smaller side. Recurse on both sides and charge each vertex on a smaller side at most $`\log_2 N`$ times. This proves (3). This is the elementary independent-directions argument behind the two-query code bound.

All degrees used below range between 1 and N. Thus for $`D\le N`$ we may use $`O(N\log(2N)/D)`$ in (3).

### 2.1. Two holes in different rows and columns

Put the holes at $`(1,1),(2,2)`$. Write z for the center of the two intact lines, position $`(3,3)`$, and x and y for positions $`(1,3),(3,1)`$ respectively. Put $`L=\log(2N)`$. Group the clauses by four dyadic degrees, computed on the full list:

* A and B for the degree of z in the last column and last row respectively;
* D for the degree of x in the last column, and E for the degree of y in the last row.

A dyadic value denotes the interval from that value to twice it, excluding the upper endpoint. Write w for a group size. Pairing z with position $`(1,2)`$ in (2), and also pairing x with y, gives by (3)

```math
         w\ll N+{N^2 L\over\max(A,B)},\qquad
         w\ll N+{N^2 L^2\over DE}.                                 \tag{4}
```

For the product $`X_xX_y`$ we can instead count choices. There are at most $`2ND`$ last-column triples with the indicated x degree. For each such triple at most $`2B`$ last-row triples are available at its z. Reverse the count as well. Therefore

```math
                      w\ll N+\min(NDB,NEA).                         \tag{5}
```

When w exceeds a sufficiently large constant times N, multiply the two counts in (5), then use (4) to get

```math
                       w^2\ll N^2 ABDE\ll N^8 L^4/w^3 .
```

This also proves the desired group bound $`w\ll N^{8/5}L^{4/5}`$ when w is small.

We sum the dyadic bounds at the end of §2.2.

### 2.2. Two holes on one line

By transposing if necessary, keep two full rows. Regard each distinct triple of columns in each row as a vertex. The list gives edges from the first row type to the second. Each witness colors every vertex by the location of its one. On every edge the colors differ, and on its own edge alone the witness produces the ordered pair $`(0,1)`$, after a common renaming of the three colors according to $`\pi`$. Indeed two full rows of a permutation determine the third. The graph is simple since repeated endpoints would give identical tests.

Group by dyadic degrees D and E of the column for color zero in the first row and the column for color one in the second row, as in (3). In each group there are at most $`2ND`$ left vertices and $`2NE`$ right vertices. The product of these two indicated columns is the exact target indicator, so

```math
                           w\ll N^2 L^2/(DE).                       \tag{6}
```

Fix a right vertex Y. Consider all two-edge paths $`Y-X-Y'`$ within the group with $`Y'\ne Y`$. At the witness for the second edge, X has color zero and $`Y'`$ has color one. Y must have color two. Thus **every** neighbor of Y has color zero or one, and any edge from such a neighbor to a vertex of color one must be the target edge. Consequently, across these paths the columns for color one at the far ends are linearly independent: evaluation at each corresponding witness gives precisely the unit pattern on them. In particular the number of paths is at most $`O(NL/E)`$, by (3). Summing over Y gives

```math
                       \sum_X d(X)(d(X)-1)\ll N^2 L ,
```

with graph degrees within this group. Thus $`w\ll N^2 L`$ and by Cauchy $`w^2\ll N^3 LD`$. Reversing sides and exchanging the two colors gives $`w^2\ll N^3 LE`$. Together with (6) this gives $`w^5\ll N^8 L^4`$.

For both counts put

```math
   S=N^{8/5}L^{4/5},\quad A_0=B_0=N^{2/5}L^{1/5},\quad
                    D_0=E_0=N^{1/5}L^{3/5}.
```

The $`O(L^4)`$ groups of size at most a large constant times N cost $`O(S)`$ in total. In every larger group with $`w\ge\lambda S,\ 0<\lambda\le1`$, write $`a=A/A_0,\ b=B/B_0,\ d=D/D_0,\ e=E/E_0`$ where applicable. By (4)–(5) in the first case,

```math
       a,b\ll\lambda^{-1},\qquad de\ll\lambda^{-1},\qquad
                  db,ea\gg\lambda .
```

Thus $`d,e\gg\lambda^2`$, whence $`d,e\ll\lambda^{-3}`$ and $`a,b\gg\lambda^4`$. In the second case (6) and the path bounds give $`de\ll\lambda^{-1},\ d,e\gg\lambda^2`$ directly. There are only $`O((1+|\log\lambda|)^4)`$ possible groups of this size. Summing in dyadic $`\lambda`$, with $`w\ll S`$ as already proved, gives Lemma 2. $`\square`$

## 3. Small supports and their large cycles

We prove the projection principle in §1 with any fixed $`1<\alpha\le2`$ in place of $`8/5`$, assuming that the conclusion of Lemma 2 is $`O_\xi(N^{\alpha+\xi})`$ for each $`\xi>0`$. Choose a fixed sufficiently small $`\epsilon>0`$. Among the sublists choose a nonempty one maximizing

```math
               t/m^{2\alpha/(1+\alpha)+\epsilon},
```

now writing t and m for its numbers of clauses and labels. We may suppose this ratio is at least one with m arbitrarily large; otherwise it is bounded. Every label has degree $`d_x\ge D=t/m`$ by maximality, and $`t=O(m^2)`$ by (2). Throughout the proof use this **original measure**, unchanged when clauses are deleted:

```math
     M=9t,\qquad |U|_d=\sum_{x\in U}d_x,\qquad
                  \|g\|_p^p=\sum_x d_x|g_x|^p,\qquad L=\log m .
```

Regard positions as edges of $`K_{3,3}`$ and call a clause double in U if the positions with labels in U contain two different simple cycles, distinguished by their edge sets. The union of two such cycles has at least six edges. With six edges it must be a $`K_{2,3}`$ or its transpose: two different rectangles sharing two edges. In that case **six**, not seven, positions suffice, and the two-row part of Lemma 2 only needed those six. For the projection principle we explicitly assume its same bound for these two six-position sets as well. In every other case there are at least seven retained edges. Thus by finitely many choices of positions and the assumed bounds, for suitably small $`\xi>0`$,

```math
 \begin{gathered}
    R=\sqrt t\,m^{\epsilon/4},\qquad s=\sqrt t\,m^{\epsilon/8},
          \qquad a=\epsilon/2,\qquad \delta=m^{-a},\\
    |U|_d\le R\quad\Longrightarrow\quad
        \#\{T:T\text{ double in }U\}
        \ll_\xi (\#U)^{\alpha+\xi}\le
        O_\xi\!\left(|U|_d R^{\alpha+\xi-1}D^{-\alpha-\xi}\right)
        \le\delta |U|_d.                                            \tag{7}
 \end{gathered}
```

Indeed $`R^{\alpha-1}D^{-\alpha}=m^{\alpha+(\alpha-1)\epsilon/4}t^{-(\alpha+1)/2}\le m^{-(\alpha+3)\epsilon/4}`$, and $`R/D\le O(m^2)`$. Empty sets are harmless.

On any retained list I, an **exact flow** is a real function on the labels with zero row and column sums on every retained clause. An exact sign is an exact flow valued in $`0,\pm1`$. On a clause it is either zero or alternates around a single simple cycle: each used row or column has degree two in its support, and there is no room for two disjoint cycles. For a sign r its cost counts the clauses of I on which these equations fail. Define

```math
          \sigma_u(g)=\operatorname{sgn}(g)1_{\{|g|\ge u\}},
                      \qquad V(u)=|\operatorname{supp}\sigma_u(g)|_d .
```

If g is an exact flow, $`P\ge2`$, and $`V(\lambda)\le R`$ for some $`\lambda>0`$, then

```math
 \int_0^\infty \operatorname{cost}(\sigma_u(g))\,d(u^P)
     \le C P\left(\delta\|g\|_P^P+M\lambda^P\right)^{1/P}
                  \|g\|_P^{P-1}.                                   \tag{8}
```

When the support itself has volume at most R, one can take $`\lambda=0`$.

To prove this, orient the edges on each clause by the sign of g, using the row-to-column direction for positive entries. Decompose the nonnegative circulation into at most nine directed simple cycles by repeatedly subtracting the least weight on a cycle, exhausting at least one edge. No cycle is used twice. Let b and e be the largest two weights in this decomposition, using zeros if necessary, and c the maximal absolute entry. For $`8e<u\le b`$, thresholding gives exactly the largest cycle with its signs. Above c it gives zero. Thus the integrated cost here is bounded by

```math
           \min(8e,c)^P+c^P-b^P\le 8(P+1)e c^{P-1},
```

since $`c-b\le8e`$. The sum of $`c^P`$ over clauses is at most $`\|g\|_P^P`$. If $`e\ge u>0`$, the clause is double in the u-threshold support. Integrating (7) for $`u\ge\lambda`$, and bounding the lower range trivially, gives $`\sum e^P\le \delta\|g\|_P^P+M\lambda^P`$. Hölder gives (8).

## 4. Installing signs

We give the details of the support bookkeeping, since discarding a clause for every intersection would be too expensive. Use the following fixed scales:

```math
 \begin{split}
 b_0&=a/100,\qquad J=\lceil2/b_0\rceil,\qquad
 \kappa_J=a^2/10^9,\qquad
 \kappa_{i-1}=a\kappa_i/10^5\quad(1\le i\le J),\\
 q_i&=\lceil m^{\kappa_i}\rceil,\qquad
 \alpha_i=m^{-2b_0-3i\kappa_J}\quad(0\le i\le J),\\
 \eta&=m^{-a^2/10^5},\qquad \theta=m^{-a^2/5000}.
 \end{split}                                                       \tag{9}
```

Thus $`\alpha_i\ge m^{-3b_0}`$. Bin i consists of volumes in $`[m^{ib_0},m^{(i+1)b_0})`$. These bins cover the range from 1 to s. A **mark** starts as a sign of support volume $`v\le s`$ in bin i. It retains that original volume and bin for accounting, but its active sign may shrink. Delete each clause on which the sign is invalid at entry. We shall ensure an entry cost at most $`m^{-100\kappa_i}v`$. An ordinary entry is required to have even the bound $`\theta v`$.

*Initial trimming.* Trim the new sign successively against earlier active signs of bins $`\le i`$. Whenever its remaining support meets one of them in volume greater than $`\alpha_i w`$, with w that sign's **original** volume, remove the intersection from the new sign. Stop when none qualify. This simulation, with any fixed tie breaking, need not change the list. Accept an ordinary entry only if at least $`v/L^{10}`$ remains. On acceptance do the indicated deletions and trims. At each trim delete any clauses where the trimmed sign now fails.

*Reverse trimming.* Trim every older active sign of strictly larger bin h against the active new one if the intersection has volume greater than $`\alpha_h v`$, with the same rule of deleting newly invalid clauses. No reverse trimming in a tie is needed.

For a mark in bin i, the total original volume of all signs used to trim it throughout its life is at most $`v/\alpha_i`$, since the removed portions were fresh. Their union with its own original support has volume $`\le(1+1/\alpha_i)v\le R`$. Every clause lost in **all** trims of this mark is double in this one union. Indeed each of the two signs just before a trim is exact on the current clauses; a new violation requires two cycles meeting with different edge sets. Hence (7) bounds the cost of all trims by $`\delta(1+1/\alpha_i)v`$. The same argument works on a finite prefix of the construction.

We now explain how to keep active multiplicities down. The normal state has fewer than $`q_i`$ active marks at each label in each bin i. Insert ordinary marks only in a normal state. On overflow take the smallest overflowing bin i and $`q_i`$ active signs there through the same label x. Align their signs at x to be positive and add them to make g. We have an exact flow with $`g_x=q_i`$, supported on volume at most $`q_i s\le R`$. Each pair of the chosen active supports meets in volume at most $`\alpha_i m^{(i+1)b_0}`$ by initial trimming and subsequent shrinking. Thus every threshold with $`u>1`$ has volume at most

```math
                     q_i^2\alpha_i m^{(i+1)b_0}<m^{ib_0}.
```

In particular bin zero cannot overflow. For $`P=\lceil16/\kappa_i\rceil`$ we have $`\|g\|_P^P\ge m^{16}`$. Integrating V against $`d(u^P)`$ gives that norm power, with loss at most M for $`u\le1`$. By (8) with zero cutoff choose a nonempty threshold with $`u>1`$ in some bin $`j<i`$, whose cost divided by volume is at most

```math
                     2CP\delta^{1/P}\le m^{-100\kappa_j}.
```

This follows from $`a/P\ge a\kappa_i/17`$ and (9). Install this threshold as a new mark. It needs no initial trimming: its overlap with an active sign of bin at most j of original volume w is at most $`q_i\alpha_i w<\alpha_j w`$, by the trimming of the larger-bin sign in either time order. Perform the reverse trims as usual, then handle any remaining overflow. At all stages multiplicities in bin i are at most $`q_i`$, since insertions only increase multiplicity in a previously nonoverflowing bin.

For every active support use the graph joining all pairs of labels of its cycle in every retained clause it meets, with multiplicity. Start with one part per mark, restricting parts when trimming. Repeatedly split a part along a cut with fewer than $`\eta`$ times the smaller side's original d-volume in crossing edges, deleting the clauses supplying such edges. Repair all marks before any ordinary insertion or rank test. No surviving clause joins different parts of a mark, and the active sign restricted to a single part is itself exact. The total splitting cost for a mark is at most $`\eta(1+\log_2 M)v`$: each time a label is charged on a smaller side, its part's volume at least halves.

For any finite prefix let $`T_i`$ sum original volumes installed in bin i. The total active volume there is at most $`q_iM`$. After initial trimming a mark retains at least $`v/L^{10}`$. Every later loss is caused by an insertion from a strictly lower bin and a new mark of original volume w can take away at most $`q_i w`$ from bin i. Thus

```math
                T_i\le L^{10}q_i(M+\sum_{j<i}T_j)
                         \le M m^{3\kappa_i},                        \tag{10}
```

where the second bound follows by induction. Consequently only finitely many insertions are possible, and splitting cannot run forever either. All deletions together cost

```math
        \sum_i T_i\big(m^{-100\kappa_i}+\delta(1+1/\alpha_i)
                        +\eta(1+\log_2 M)\big)=o(t).                 \tag{11}
```

Moreover $`\sum_i T_i/D=o(t)`$, since $`D\ge m^{(\alpha-1)/(\alpha+1)+\epsilon}`$. These estimates hold also during an overflow cascade.

## 5. Quadratic rank and a rejected threshold

At a fully split normal state let E be the space of exact flows on the surviving clauses and K the span of the current active signs restricted to single parts. Use d-orthogonality to write $`E=K\oplus H_0`$. Define a symmetric bilinear map W on functions of the labels by using fixed positions r and s in distinct rows and columns and putting in each surviving clause the value

```math
                           W(f,g)=f_r g_s+f_s g_r.
```

Here the subscript means the label in that position on the clause and is unrelated to the support cutoff s. By (2), applied to the centered witnesses (adding back $`1/3`$ in the affine terms), the span of $`W(E,E)`$ has dimension at least the number of surviving clauses minus $`m+1`$.

If w is an active sign on one part with support U, the rank of $`W(w,E)`$ is at most $`\#U`$. On a clause it meets, the values of any flow on the cycle of w determine the entire matrix linearly: the complement is a forest, since two rectangles always meet in an edge, and one can solve successively at leaves. Hence only the coordinates in U are needed. Summing over all parts of all active marks costs at most $`\sum_i T_i/D=o(t)`$, with no need for disjointness across marks. By (11),

```math
                        \dim H_0\ge \sqrt t/2                         \tag{12}
```

for large m. We use only the current space K, not its history.

**Lemma 3.** If a candidate sign r of volume $`v\le s`$ and cost at most $`\theta v`$ is rejected by initial trimming, there is an integer-valued $`h\in K`$ with

```math
                         \|r-h\|_2^2\le 2v/L^{10}.                    \tag{13}
```

**Proof.** Let $`U_1,\ldots,U_l`$ be the active supports used to trim r in the simulation, with signs $`u_j`$. Their union with the support of r is a set A of volume at most $`(1+1/\alpha_i)v\le R`$ if v is in bin i. Set

```math
                 r_j=r\,1_{U_j\setminus\bigcup_{k<j}U_k}.
```

On a clique from a clause of the graph of $`u_j`$, the values of $`r_j u_j`$ are constant unless the clause fails r or is double in A. Indeed, on a valid nondouble clause every cycle seen in A must be the same cycle. The sign r there is zero or agrees with $`u_j`$ up to a common sign, and any previous trimming support removes the whole cycle or none of it.

Put $`Q=\sum_i q_i`$. A clause contributes to at most $`9Q`$ such graphs, and at most fifteen edges per graph. Within each part of $`U_j`$, round $`r_j u_j`$ to its most frequent value by d-volume in $`\{-1,0,1\}`$. The volume changed is at most twice the number of edges with unequal values divided by $`\eta`$, by applying the split condition to each nonchosen value. Multiplying back by $`u_j`$ gives $`h_j\in K`$. By (7), and using multiplicity at most Q for the overlaps of errors,

```math
         \left\|\sum_j(r_j-h_j)\right\|_2^2
         \ll {Q^2\over\eta}\big(\theta+\delta(1+1/\alpha_i)\big)v
         =o(v/L^{10}).
```

The leftover $`r-\sum_j r_j`$ has squared norm below $`v/L^{10}`$, proving (13) with $`h=\sum_j h_j`$. $`\square`$

## 6. Extracting directly from a large coordinate

We prove that at every fully split normal state an ordinary insertion is possible. By (10) that is a contradiction.

Take the d-orthogonal projection onto $`H_0`$. The sum over x of the squared norms of evaluation at x on $`H_0`$, multiplied by $`d_x`$, is its dimension (sum over an orthonormal basis). Thus by (12) choose $`g\in H_0`$ with $`\|g\|_2=1`$ and

```math
                         c=\|g\|_\infty\gg t^{-1/4}.
```

Put $`\lambda=c m^{-a/12}`$, $`P=\lceil120/a\rceil`$. The volume at this threshold is at most $`\lambda^{-2}\ll\sqrt t\,m^{a/6}<s`$. Even if g is supported everywhere, we have

```math
 M\lambda^P\ll m^{-8}\|g\|_P^P,\qquad
 \int_0^\infty\operatorname{cost}(\sigma_u(g))\,d(u^P)
              \ll P\delta^{1/P}\|g\|_P^P=o(\theta\|g\|_P^P)
```

by (8), since $`a/P\ge a^2/121`$. In the integral of V against $`d(u^P)`$, the portion below $`\lambda`$ is negligible, as is the portion with cost exceeding $`\theta V`$. Since
$`\int_\lambda^c d(u^P)/u^P=P a L/12\le 11L`$, there exists $`u\ge\lambda`$ with

```math
          v=V(u)>0,\qquad \operatorname{cost}(\sigma_u(g))\le\theta v,
                     \qquad u^P v\ge \|g\|_P^P/(30L).                \tag{14}
```

Its volume is at most s.

Set $`r=\sigma_u(g)`$. If rejected, use (13) and $`g\perp K`$. Since $`P'=P/(P-1)\le2`$, integrality gives
$`\|r-h\|_{P'}^{P'}\le\|r-h\|_2^2`$. Hence

```math
       u v\le\langle g,r\rangle_d
         =\langle g,r-h\rangle_d
         \le\|g\|_P (2v/L^{10})^{1/P'}
         \le uv(30L)^{1/P}(2/L^{10})^{1/P'}=o(uv),
```

impossible. This proves the projection principle and, with Lemma 2, Theorem 1. $`\square`$

The one-step extraction here is useful because the local space on a clause is not just one signed triangle equation. In particular we did not assume any low-p contraction for an operator on these nine coordinates. The dependence on ordinary non-redundancy enters both through the simultaneous column identifications in §2 and through the use of a common exact space in (12).
