# The first hole of a three-prime cyclotomic polytope

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

**中文导读。** 固定三个不同的奇素数 $p<q<r$。圆分多面体的维数约为 $pqr$；它的整数分解性第一次失效，却发生在与最大素因子 $r$ 同一量级的次数上。允许正负号时，若 $q/r$ 很小，首次失效次数与 $r$ 的比值趋于一。下界来自两素因子问题中极体的边方向；上界只用少数几条坐标线，正号情形还要把给定边际的稀疏表补齐。

## 1. Result and conventions

Let $p<q<r$ be distinct odd primes. Put $L_m=\mathbb Z[\zeta_m]$, where $\zeta_m=\exp(2\pi i/m)$, and let $C_m$ be the convex hull of the $m$th roots in $L_m\otimes_{\mathbb Z}\mathbb R$. Write $\delta_m$ for the least positive integer $k$ for which some point of $kC_m\cap L_m$ cannot be written as the sum of $k$ lattice points of $C_m$, with $\delta_m=\infty$ if there is none.

**Theorem.** We have

$$
 \begin{aligned}
         r&\le\delta_{2pqr}\le r+2q+2p-12+\mathbf1_{p=3},\\
         r&\le\delta_{pqr}\le 10^4r.
 \end{aligned}                                                     \tag{1}
$$

For $p\ge59$ the second upper bound can be replaced by $11r$. In particular $\delta_{2pqr}/r\to1$ whenever $q/r\to0$. The same bounds apply if the listed prime factors are raised to arbitrary positive exponents, with no new prime factors. The constants in the positive case are deliberately loose. We do not assert exact minima for individual orders.

A step at $pqr$ has three indices $x,y,z$ on axes of lengths $p,q,r$; it is the product of the corresponding prime-order roots. Passing to $2pqr$ allows both signs and leaves the lattice unchanged. We call these two models positive and signed. In either model the lattice points of the polytope are just the steps and zero: the steps have norm one in the average squared conjugate metric, and any nonzero lattice point has norm at least one by the arithmetic-geometric mean inequality and the integral field norm. Strict convexity now suffices. Thus the cost of a word is the number of steps, allowing zero padding.

For clarity, write $V(f)$ for evaluation of an array on the positive steps. Over any abelian coefficient group $G$ the kernel in $L_{pqr}\otimes_{\mathbb Z}G$ consists of sums of functions each missing one coordinate. Indeed the tensor basis obtained by dropping one anchor on each axis is a lattice basis by the prime relations and the degree formula. Its coordinates are the mixed differences at the anchors, and vanishing of these differences gives precisely the stated decomposition. In particular the arrays of real linear functionals on the positive steps are exactly the zero-line-sum arrays.

The companion [N] gives a normality classification. Here we use only its small-colour certificate in one bounded-prime range of the positive upper bound.

## 2. A lower bound from primitive edges

Use either sign convention throughout this section, and denote the real gauge in the two-prime model by $g$. It is the least sum of entries over nonnegative real tables representing a given vector in the positive case, and the least sum of absolute entries over real tables in the signed case.

**Integrality for two axes.** For a lattice point $x$, $g(x)$ is its integer word cost. In fact fix an integer representative. Every real representative differs from it by $u_i-v_j$. Replace both $u_i,v_j$ by their floors after adding a common uniform number in $[0,1)$. Each new entry is an integer rounding of the old entry, with its old expectation. Nonnegativity is preserved if required, and expected absolute cost is unchanged since adjacent integers cannot lie on strictly opposite sides of zero. Apply this to a real optimum.

The polar for this gauge is the set of zero-row-sum, zero-column-sum tables $A$ satisfying $A_{ij}\le1$ in the positive case and $|A_{ij}|\le1$ in the signed case. It is bounded. **Every edge is parallel to an integral table $D$ for which both signs belong to the polar.** At a relative interior point of the edge consider the entries not at a bound as edges of a bipartite graph. A nonzero direction supported on these entries with zero line sums implies a cycle, since a forest permits successive leaf deletion. Alternating $1,-1$ along a simple cycle gives the required $D$: both small perturbations are feasible at the chosen point and so must be along the edge.

For an integral vector in the three-prime model choose two-prime lattice coefficients $x_1,\ldots,x_r$ in its expansion on the last axis. The real cost is

$$
                     \min_b F(b),\qquad
             F(b)=\sum_{i=1}^r g(x_i-b).                        \tag{2}
$$

Indeed the sole last-axis relation is the sum of the steps. The integer cost is the minimum of the same expression for lattice $b$ by two-axis integrality. A real minimizer exists by coercivity. If the real cost is below $r$, some $g(x_i-b)<1$. Move on the line $b_t=x_i+t(b-x_i)$. For any edge direction $D$ as above we have

$$
 D(x_j-b_t)=D(x_j-x_i)-tD(b-x_i),\quad
 D(x_j-x_i)\in\mathbb Z,\quad |D(b-x_i)|<1 .
$$

The sign, including zero, is constant for $0<t<1+\eta$ for some common $\eta>0$, by finiteness. Thus every linear objective $A\mapsto A(x_j-b_t)$ has the same maximizing vertices throughout this interval: a vertex is maximizing if and only if it has no improving incident edge, by the tangent cone at the vertex. Consequently $F(b_t)$ is affine on that interval. It attains a minimum at $t=1$, so by continuity it also attains the minimum at $t=0$. This gives a lattice minimizer. In particular no integer degree below $r$ can have a hole.

For the prime-power extension in the theorem, $L_m$ is the direct sum of $m/\operatorname{rad}(m)$ rotated copies of $L_{\operatorname{rad}(m)}$ by the degree formula and grouping of exponents. Each step belongs to just one summand. Both real and integer costs add, so the lower bound just proved and the witnesses below pass to the extension.

## 3. A line construction and a signed witness for $p\ge5$

We first describe a device used twice. Select some full coordinate lines, no three through a point. Their **contacts** are the pairwise intersections. Mark the points lying on exactly one selected line. Suppose:

1. On each axis there is a label which does not occur as a fixed label of any selected line.
2. Every connected component of the graph of lines, joined at contacts, contains an odd cycle.
3. There is a functional taking prescribed values $\pm1$ on the marks, of modulus strictly less than one elsewhere in the signed model. In the positive model the prescribed values must all be one, and the remaining values need only be strictly below one.

Then, if the number of marks is $2h$, the half-sum of the **oriented** marked steps is a hole in degree $h$. Indeed, the indicator of the marks modulo two is the sum of the selected line indicators. Each whole line sums to zero, so the half-sum is integral, independently of signs. A real relation supported on the marks is a sum of constant multiples of the selected line indicators: use the anchors in condition 1 in the mixed difference. Terms at two or three anchors vanish, and the terms at one anchor read off the line constants. At each contact the two constants must sum to zero. Condition 2 makes all constants zero. Thus the oriented steps are linearly independent; condition 3 forces a word of cost $\le h$ to use only those steps, which is impossible by uniqueness of the half-coefficients.

For $p\ge5$ write each level $z$ as a $p$-by-$q$ matrix with rows indexed by $x$, columns by $y$, starting at 0. Select two vertical lines at $(0,0),(1,1)$. At each of $z=0,1$ select row 0 and column 1. At $z=2$ select rows 0 and 1 and columns 2 and 3. There are no triple contacts. The graph is connected: the vertical lines are joined both by a path of length three through level 0 and by a path of length four through level 2. Unused labels exist. The count of marks is

$$
       2(r-3)+2(p+q-4)+2(q-3)+2(p-2)=2(r+2q+2p-12).                 \tag{3}
$$

Here are explicit values of the functional, level by level.

- In $A_0$ put $1/2$ at the three contacts $(0,0),(0,1),(1,1)$. Fill the rest of row 0 by signs of sum $-1$ and the rest of column 1 by signs of sum $-1$. On the remaining rectangle put

$$
 (A_0)_{xy}= -\frac{(A_0)_{0y}}{p-1}
              -\frac{(A_0)_{x1}}{q-1}
              -\frac{1/2}{(p-1)(q-1)} .
$$

This gives zero row and column sums, with strict modulus bound on the rectangle. Set $A_1=-A_0$.

- In $A_2$ put zero at the two vertical contacts. In rows 0 and 1 put $1/2,-1/2$ in columns 2 and 3 respectively. Fill the other positions of row 0, namely columns $1,4,\ldots,q-1$, by balanced signs. Put their opposites in row 1 at columns $0,4,\ldots,q-1$ in that order. The remaining entries of column 2 get signs of sum $-1$, and column 3 gets their opposites. In each other column distribute the negative of the first two entries' sum equally over the $p-2$ remaining positions. This last correction has modulus at most $1/(p-2)$, and its sum on each row is zero.

- Let $C$ be the difference of the matrices $(e_i-u)(e_i-v)^{\mathsf T}$ for $i=0,1$, in this order, where $u,v$ are uniform probability vectors on the rows and columns numbered at least two. Then $C$ has zero row and column sums, values $1,-1$ on the vertical lines, and other entries of modulus at most $1/(p-2)$. Take the remaining $r-3$ levels to be

$$
                     \pm C-A_2/(r-3)
$$

with signs balanced. These have the required strict inequalities off the vertical lines since $r\ge11$. The sum of all levels is zero.

This proves the signed upper bound for $p\ge5$.

## 4. A signed witness for $p=3$

Use $K=\mathbb F_2^2$ with labels $0,1,2,3$ in binary notation and addition $\oplus$. The first axis has colours $i=1,2,3$. On the second use colours $j=0,1,2$ with multiplicities $m=q-2,1,1$. On the last use $k=0,1,2,3$ with multiplicities $n=r-4,1,1,2$. Mark $i=j\oplus k$. There are $2r+2(q-3)+2(q-2)=2(r+2q-5)$ marks.

We check both integrality of the half-sum and independence. Over any abelian group a relation supported on the marks has its first two slices minus the third of the form $u_i(j)-v_i(k)$ for $i=1,2$, by the kernel description. Initially these functions are on individual indices. Diagonal zeros force common values for each repeated colour $0,1,2$ on either side; the two columns of colour 3 agree in both functions by using row 1 for the first function and row 2 for the second. Normalize the common values at colour 0 to zero. Edges of difference 2 force $u_1(2)=0$, $v_1(3)=u_1(1)$; edges of difference 1 give $u_2(1)=0$, $v_2(3)=u_2(2)$. At $(j,k)=(0,3)$ and $(1,2)$ the two differences must agree, giving

$$
             u_1(1)=u_2(2)=-u_1(1).
$$

Conversely for a common value $\tau$ killed by two these digit functions realize the relation with value $\tau$ on all marks. Thus there is no real relation, and modulo two the marked indicator is a relation.

For a functional we give a zero-sum three-vector at each pair of individual indices on the last two axes. Put

$$
 b_1=(1,-9/20,-11/20),\qquad b_2=(-9/20,1,-11/20),\qquad
 b_3=(-1/2,-1/2,1).
$$

Give the $m$ individual rows of colour zero signs $s_j$ of sum one, and the $n$ individual columns of colour zero signs $t_k$ of sum one. For row and column colours both in $\{1,2\}$ put $b_3$ off the diagonal and $-b_i-b_3$ at $(i,i)$. At a row of colour zero and column $i\in\{1,2\}$ put $s_j b_i$; at row $i$ and a column of colour zero put $t_k b_i$. In the zero-by-zero rectangle put

$$
       -(b_1+b_2)\big(s_j/n+t_k/m-1/(mn)\big).
$$

Its modulus in each coordinate is at most $(11/10)(7/9)<1$ since $m,n\ge3$. Each row and column sum so far is zero. Finally write $c_i$ for the vector with $1$ in coordinate $i$ and $-1/2$ in the other two. In the first column of colour 3 put $s_j c_3$ on rows of colour zero and $c_2,c_1$ on rows 1 and 2; use its negative for the other column. This completes a functional of modulus one exactly at the marks. Orient the steps by their signs and apply the half-sum argument in §3. In particular the signed order $210$ has a hole already in degree $12$.

## 5. Positive words for $p\ge59$: two odd cycles

Now the functional must equal **positive** one on the marks. Equivalently we seek $U$ equal to zero there and strictly positive elsewhere, with each coordinate line of length $s$ having sum $s$; the functional is $1-U$.

Use the coordinates $(x,y,z)$ in order of increasing axis length. Start with one cycle of seven lines, listing their variable axis and their two fixed labels by a star:

$$
 (*,0,0),\ (1,*,0),\ (*,1,0),\ (2,1,*),\
 (*,1,1),\ (0,*,1),\ (0,0,*).
$$

Consecutive lines meet, including the last and first, with no other contacts. Make a second copy by translating all fixed labels by $(3,2,2)$. These copies have no cross contacts. We call the first six $x$-labels and first four $y,z$-labels the core labels, numbering from zero.

For one cycle let $s_1,\ldots,s_7=p,q,p,r,p,q,r$ be the lengths in order. Put a mass $t_i$ at the contact of line $i$ with line $i+1$ modulo seven. Choose half-odd integers $t_i\in(0,p)$ satisfying

$$
                     t_{i-1}+t_i\equiv s_i\pmod p.              \tag{4}
$$

Indeed write $t_i=n_i+1/2$. The equations on $n_i$ modulo $p$ are uniquely soluble by alternating around the odd cycle, since $p$ is odd. Take $0\le n_i<p$. The sums on the left lie between zero and $2p$, strictly, so for $s_i=p$ we get equality. For a long line of length $s_i=q$ or $r$, the number

$$
                         a_i=(s_i-t_{i-1}-t_i)/p
$$

is a nonnegative integer since $s_i>p$. Attach $a_i$ new short lines in the $x$ direction, intersecting that long line at new labels on its variable axis. Use distinct noncore labels on each axis across **both** copies. There are enough, since fewer than $4q/p$ and $4r/p$ are needed. Each new line is a leaf; give its contact mass $p$. All selected lines have now received their full required mass, taking zero elsewhere along them. There is still an unused label on each axis.

The graph consists of two seven-cycles with leaves. The copies have equal numbers of marks, and the half-count is

$$
                 3p+2q+2r-14+\sum_i a_i(p-2)
                   \le 3p+4q+4r\le11r .                         \tag{5}
$$

It remains to complete the line sums without any further zeros. We give the details since positivity of a completion does not follow from the contact graph alone.

### A small completion lemma

Suppose prescribed positive row and column masses $R_i,C_j$ have common sum $T$. A set of forbidden cells in each row has column mass at most $T/10$, and in each column has row mass at most $T/10$. There is then a table with those margins, zero on the forbidden cells, and strictly between zero and twice $P_{ij}=R_i C_j/T$ elsewhere.

Start with $P$. For each forbidden cell $(i,j)$ remove $P_{ij}$ and average the following four-cycle adjustment. Draw $i',j'$ independently with laws $R/T,C/T$, conditioning on all three other corners being allowed. This event has probability at least $7/10$ by the union bound. Add the removed mass at $(i,j'),(i',j)$ and subtract it at $(i',j')$. Every adjustment preserves margins. At an allowed cell the total subtraction divided by its original mass is at most $1/7$, since the total forbidden mass is at most $T/10$. Each of the two kinds of addition is similarly at most $1/7$ of its original mass, by the row and column hypotheses. This proves the lemma.

### Completion of the three-dimensional table

For each of the six core $x$ labels work on its $q$-by-$r$ slice. At most one row and at most one column is selected as a long line in this slice. Delete them, keeping the assigned entries. At the remaining positions of selected short lines put zero: their contacts, if any, are in the deleted rows or columns.

There are exactly two special $(y,z)$ positions, one in each copy, at which two long lines meet without a short line, namely $(0,1)$ and $(2,3)$. At any of these positions still in the remaining rectangle put $1/100$. Treat the short-line positions and these special positions as forbidden for the rest of the slice completion.

Every remaining row and column has positive residual mass: at most one deleted entry of size at most $p$ and two payments of $1/100$ have been removed. The residual masses are bounded by $r$ and $q$, respectively, and their common total is at least

$$
                       qr-q-r-2/100\ge0.95qr.
$$

In a row at most $4+r/p$ positions are forbidden: at most two original short lines, at most $r/p$ leaves if the row is core (there is at most one long line in that direction at this label), or at most one leaf otherwise, and at most two special positions. The corresponding column bound is $4+q/p$. The forbidden fractions in the lemma are therefore at most $5/(0.95p)<1/10$. The resulting free entries have size at most $(1+2/7)/0.95<2$, by the sharper estimate in the proof of the lemma.

At every $(y,z)$ distribute what is left of the required $x$-line mass $p$ equally over the $p-6$ remaining slices. For selected short lines this is zero, as required. At a special position at most $p-1/2+5/100$ was assigned. Elsewhere off selected short lines each of the six previous entries is below two, since any nonzero contact outside a short line would be special. Thus all other remaining entries are positive. Each new slice has its row and column sums automatically, by subtraction from the totals across $x$. This is the desired completion, proving (5) gives a hole by §3.

## 6. Positive words for bounded $p$: a padding construction

Suppose $p<59$. If $q<8p$ the companion [N, Theorem] gives a hole of degree at most $pqr/2<4p^2r$. To stay within $10^4r$ even at $p=53$, use [N, (4)] directly: its degree is at most $p(qr+1)/8+p/2<2p^2r$.

Now $q\ge8p$. Choose starting lengths $q_0=7p+(q\bmod p)$, $r_0=7p+(r\bmod p)$. These are just box sizes, not necessarily primes. On the first axis use the balanced counts $n_1,n_2,n_3$ from [N, §2]. On the second and third axes each nonzero colour of $K$ has $2p$ indices, all remaining indices having colour zero. Thus the zero proportions are strictly between $1/7$ and $2/5$. Mark as in [N] by $i=j\oplus k$. The base half-count is integral, since for a nonzero $i$ the number of pairs with $j\oplus k=i$ is even. By [N, §§2–4] the indicator is a relation modulo two, the marks have no real relation and a zero-line-sum functional equals one exactly there and is strictly below one elsewhere. In this application a relation means a sum of functions missing an axis, and a zero-line-sum table annihilates every such sum. All these statements hold on the box itself; the coefficient calculations and interpolation do not require the lengths to be prime.

Add the new $y$ indices in groups of $p$, and similarly for $z$. First give every new index colour zero, extending the marking. On the new-by-new region there are no marks. Modify the other two strips as follows, describing one group of new $y$ indices against the base $z$ indices.

At a column of nonzero colour $i$ the initial marks on the $x$ axis are the set $S$ of $n_i$ indices of colour $i$. Number the $p$ new rows and the $x$ labels by residues modulo $p$. At offset $c$ assign to each $x\in S$ the new row $x+c$. Flip the marking on the whole $x$-line of each assigned row. Use every offset twice among the $2p$ columns of this colour. Nothing is done at columns of colour zero. The other strip is the transpose construction.

Each flip preserves the relation modulo two. At a modified column the new number of marks is $2n_i(p-n_i)$, so the total number is even. To exhibit a functional, again write it as $1-U$. Keep the old functional on the base. At a modified column, within each new group put mass $p$ on the assigned label of an assigned row and zero on all other labels of that row. In an unassigned row put zero on $S$ and $p/(p-n_i)$ on its complement. These masses vanish on all new marks, though possibly at additional positions. Each such square has row and column sums $p$. Moreover each new row and each $x$ label see total mass $2p$ over the columns of a fixed nonzero colour: this follows by rotating through the offsets twice. Use $U=1$ everywhere not yet filled. This gives the required line sums and a functional equal to one on the marks and bounded above by one everywhere.

The half-sum of the extended marks is an integral point. If it had a word of cost at most the half-count, the functional would force support at value one. Restrict the difference between the word and the half-table to the original box. It is still a sum of functions missing an axis, and now supported entirely on the original marks. Their real independence gives a contradiction. Thus no strict inequality was required in the added strips.

The base half-count is at most $8p^3$: for each nonzero $i$ the number of corresponding pairs is $2p(q_0+r_0-8p)\le16p^2$. Each added group costs at most

$$
           2p\sum_{i=1}^3 n_i(p-n_i)\le 4p^3/3.
$$

There are $(q+r-q_0-r_0)/p$ groups. Hence the total is at most $4p^2(q+r)/3\le 8p^2r/3<10^4r$, as asserted.

**Reference.** [N] [*A volume-two face and the normality of cyclotomic polytopes*](normality.md), §§2–5. Its integer tables are used only in §6.
