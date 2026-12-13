# An ordered area bound and the exponent of BCK non-redundancy

*Research manuscript, 13 December 2026. Proposed proof; not externally refereed. No priority claim. Uses the elementary estimates in [Independent triangle areas](independent-triangle-areas.md), denoted by [A].*

> **导读**　把三个变量涂成三种不同的颜色，但偏偏禁止其中一种排列。多少条这样的约束能做到每一条都独立不可删？本文把上界的幂指数从 $`4/3`$ 降至 $`1+o(1)`$。实际上即使只要求按顺序加条件、每次都排除至少一个尚存的解，结论也成立。办法是倒放过程，只为已经见过的局部符号方向付一次费，而未被这些方向解释的空间，虽可不断变化，累计新增维数仍不超过变量个数。这里没有证明精确线性上界。

## 1. The result and the distinction between two predicates

A clause uses an ordered tuple of variables over a fixed finite domain D. For a predicate R let $`\operatorname{NRD}(R,n)`$ be the largest size of a list on n variables for which each clause can be falsified while all others are satisfied. Write $`L(R,n)`$ for the largest number of clauses that can be added one at a time, starting with the empty list, each time strictly decreasing the set of satisfying assignments. Equivalently, each clause has a witness that falsifies it and satisfies all earlier clauses. Then $`\operatorname{NRD}(R,n)\le L(R,n)`$.

The chain length counting sets rather than strict inclusions is $`L(R,n)+1`$. Indeed, given any strictly descending chain of such sets, choose at each step an assignment lost and a clause defining the new set that it violates. The chosen clauses have the required witnesses. Conversely the prefix solution sets of any witnessed list give such a chain.

Use the convention

```math
    \mathrm{BCK}=\{021,102,120,201,210\}\subseteq\{0,1,2\}^3 .
```

These are all permutations except $`012`$.

**Theorem 1.** As $`n\to\infty`$,

```math
 \lfloor n/3\rfloor \le \operatorname{NRD}(\mathrm{BCK},n)
 \le L(\mathrm{BCK},n)
 \le n^{1+O(\sqrt{\log\log\log n/\log\log n})}.
 \tag{1}
```

The lower bound takes disjoint clauses. In fact the upper bound holds with any subset of the six permutations in place of BCK.

[Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, Theorem 1.1](https://arxiv.org/pdf/2610.38664v1#page=3) give $`O(n^{4/3})`$ for non-redundancy and [ask in §6](https://arxiv.org/pdf/2610.38664v1#page=22) about tightness and the possibility of $`O(n)`$. The proposed bound rules out tightness at exponent $`4/3`$, but does **not** establish $`O(n)`$ or give a superlinear lower bound. The quadratic witness and the use of a real encoding are close to their ideas. We use a different rank estimate and treat ordered witnesses.

A distinction is essential. For the nine-variable Boolean predicate whose allowed words are the five corresponding permutation matrices, a row is a *tuple of three variables*, not a single variable in D. We do not prove (1) for that predicate.

### Weighted sparsification

Give the clauses arbitrary nonnegative weights. There is a reweighted subset of size

```math
           \epsilon^{-2} n^{1+O(\sqrt{\log\log\log n/\log\log n})}
              \qquad(0<\epsilon<1)
```

preserving the total weight of **violated** BCK clauses on every assignment up to relative error $`\epsilon`$. Equivalently one preserves the satisfied value for the complement predicate. Indeed merge duplicate clauses, then use the binary code whose words are the violation patterns of all assignments on the list. An upper triangular square submatrix with diagonal ones (allowing row and column reorderings) has size at most $`L(\mathrm{BCK},n)`$, by the witness definition. The assertion follows by [Brakensiek and Guruswami, Theorem 1.3](https://arxiv.org/pdf/2411.03451#page=7), with at most $`n^3`$ coordinates and a polylogarithmic loss. This is an existence assertion, not a construction algorithm.

## 2. Ordered triangles

Use m labels and an ordered list of t triples $`T_j=(x_j,y_j,z_j)`$, with distinct entries in each triple. For $`I\subseteq[t]`$, write

```math
 E_I=\{u\in\mathbb R^m:\ u_{x_j}+u_{y_j}+u_{z_j}=0\ (j\in I)\}.
```

Define a linear map W on the exterior square of the ambient real space by

```math
         W(u\wedge v)_j=u_{x_j}v_{y_j}-u_{y_j}v_{x_j}.
```

Let F be the space of vectors of the form $`(a_{x_j}+b_{y_j}+c_{z_j})_{j\le t}`$, with $`a,b,c\in\mathbb R^m`$ arbitrary.

**Ordered triangle theorem.** Suppose that for each i

```math
           e_i|_{[i]}\in
             \left(F+W\big(\textstyle\bigwedge^2 E_{[i]}\big)\right)|_{[i]},
 \tag{2}
```

where $`e_i`$ is the i-th coordinate vector. Then

```math
               t\le m^{1+O(\sqrt{\log\log\log m/\log\log m})}.
 \tag{3}
```

No single space of exact solutions for the whole list needs to witness all its rows. The spaces $`E_{[i]}`$ can keep losing dimensions.

Here is how this gives Theorem 1. Fix witnesses to an ordered BCK list.

* When a witness puts a non-permutation on its own clause, some color occurs a number of times other than one. The count of this color minus one at every clause is of the form $`a_x+b_y+c_z`$ and vanishes at all earlier clauses. These vectors are triangular on the indicated indices, so there are at most $`3n`$ such steps.
* In the remaining sublist the witness at i puts $`012`$ on its own clause and a different permutation on each earlier clause. Write

```math
        u_x=1_{\{\text{color of }x=0\}}-1/3,\qquad
        v_x=1_{\{\text{color of }x=1\}}-1/3
```

for this witness. The two vectors belong to $`E_{[i]}`$ of the sublist. The product $`(u_x+1/3)(v_y+1/3)`$ detects exactly the desired permutation on this prefix. Modulo F it equals half the area, by

```math
                 u_x v_y+u_y v_x=u_z v_z-u_xv_x-u_yv_y.
                 \tag{4}
```

All three entries of each retained triple are distinct. This proves (2) on the sublist.

For any subset of the permutations, split the remaining steps according to the permutation at their own witness and use the corresponding two color indicators. This costs a constant factor only.

There is a more general consequence. Fix maps $`\phi_i:D\to\mathbb R^b`$, $`1\le i\le3`$. Require first that the three vectors $`\phi_i(x_i)`$ sum to zero. Within this zero set impose any fixed finite list of quadratic equations on their coordinates (polynomials of degree at most two). The resulting predicate satisfies the upper bound in (1). To see this, use three copies of every variable, one for each position. Failure of the initial sum is dealt with by the first triangular argument. When the sum passes, any nonzero test at the witness which vanished at earlier steps gives, after division by its value, (2). Indeed eliminate the third vector by the sum, absorb all one-position terms into F, and apply (4) coordinate by coordinate to the cross terms. This works with repeated input variables by the use of copies.

## 3. A version of local extraction with small unresolved dimension

We record carefully the modifications to [A]. The fixed weights used there are important here, since **arbitrary** additional deletions must now be allowed. We count deletions used to maintain the estimates separately from these extra deletions.

Choose $`0<\nu\le1`$, fixed for now, and pass to a nonempty ordered sublist maximizing $`t/m^{1+\nu}`$, counting only the labels used and renaming the counts t and m. Condition (2) is hereditary: restrict each witness to the retained labels and clauses. It also gives $`t\le3m+\binom m2`$, by putting the witnesses into a triangular matrix and using the dimension of $`F+W(\bigwedge^2\mathbb R^m)`$. Argue by contradiction with $`t\ge m^{1+\nu}`$ and m large.

Use original degrees $`d_x`$, $`D=t/m`$, $`M=3t`$, $`L=\log m`$ as in [A]. In particular $`d_x\ge D`$, $`m\le M\le 3m^2`$ for large m. Define

```math
 a=\nu^2/1000,\quad \delta=m^{-a},\quad
 R=M m^{-\nu/8},\quad s=M m^{-\nu/4},\qquad p=1+a .
 \tag{5}
```

For any set U of d-volume at most R the number of triples contained in U is at most

```math
         D\#U\,(\#U/m)^\nu\le \delta |U|_d .
```

This is [A, (3)], using $`\#U/m\le3m^{-\nu/8}`$. Repeated pairs of labels are harmless: the pivot argument counts triples with multiplicity, and the pair graphs can be multigraphs.

Use [A, (8)] with this a for all the bin parameters $`b_0,J,\kappa_i,q_i,\alpha_i`$. In particular

```math
        b_0=a/100,\quad J=\lceil 2/b_0\rceil,\quad
        \kappa_J=a^2/10^9,\quad
        \kappa_{i-1}=a\kappa_i/10^5.
```

There are enough bins since $`s\le 3m^{2-\nu/4}`$. Take

```math
   \eta=m^{-a^2/10^5},\qquad\theta=m^{-a^2/5000},\qquad
   \beta=m^{-a^2/2000},\qquad N=\lfloor m^{a^2/1000}\rfloor .
 \tag{6}
```

Here is the procedure and the assertion we need.

**Lemma 3.** Under successive arbitrary deletions of triples there is a maintenance procedure, allowed to delete some further triples at its expense, which restores the following situation before each further arbitrary deletion. Let I be the remaining list of indices.

* A space $`K\subseteq E_I`$, initially zero before starting the procedure, only grows. It is spanned by signs recorded during maintenance.
* Each recorded sign belongs to a mark. At the creation of a mark it has an original sign u, exact on the surviving list after its entry cost. Every sign ever recorded for this mark is the restriction of u to a subset of its support, extended by zero. It is exact at the time of recording and thereafter.
* With d-orthogonality,

```math
                     \dim(E_I\cap K^\perp)<m^{\nu/2}.
                     \tag{7}
```

Over the entire procedure the sum of cardinalities of the original mark supports is $`o(t)`$, and only $`o(t)`$ triples are deleted at its expense.

**Proof.** Use the marks, trimming and overflows of [A, §3] and splitting of [A, §4]. On the active support of each mark split its pair graph at d-conductance $`\eta`$ as there. Add to K all the active signs restricted to the resulting parts. **Never subtract a vector from K, even if its mark shrinks.** At insertion one may also include the original sign as soon as it becomes exact. An arbitrary deletion can only help exactness. It may make a part splittable again, in which case we continue the splitting of that part, never merging parts. After completing splits and resolving overflows, if (7) fails we make an ordinary insertion of entry cost at most $`\theta`$ times its volume and repeat.

We detail why the estimates of [A] apply to this procedure.

* In trimming and in forming the sum of aligned signs at an overflowing coordinate, the volumes used are bounded respectively by $`(1+1/\alpha_i)s`$ and $`q_i s`$, both at most R. The power $`P=\lceil16/\kappa_i\rceil`$ estimate [A, (6), (9)] uses $`\delta`$, not p. The resulting smaller mark of bin j costs at most $`m^{-100\kappa_j}`$ times its volume and escapes initial trimming. Ordinary entries have the same cost bound by (6).
* The multiplicity and charging estimates [A, (10)–(11)] are unchanged. Arbitrary deletions do not themselves trim any mark, and each label is on the charged smaller side of a split at most $`1+\log_2 M`$ times per mark. Thus there are finitely many insertions even over the whole history. The total original d-volume in bin i is at most $`M m^{3\kappa_i}`$, and the expense for maintenance is $`o(M)`$, since $`\eta L m^{3\kappa_J}=o(1)`$ and $`\delta m^{3b_0+3\kappa_J}=o(1)`$. Dividing the summed volumes by D gives $`o(t)`$. All these statements are bounds for every finite prefix.
* For a rejected threshold of volume v and cost at most $`\theta v`$, the integer approximation [A, (13)] in K is still available. It only uses the **current** parts, and with $`Q=\sum q_i`$ the error term before accounting for the leftover is bounded in squared norm by

```math
         \frac{24Q^2}{\eta}
              \big(\theta+\delta(1+m^{3b_0})\big)v=o(v/L^{10}).
```

Thus keeping old signs in K does not weaken the approximation.
* Finally check availability of the ordinary insertion if (7) fails. With $`\Pi`$ the orthogonal projection on $`E_I\cap K^\perp`$, the trace gives an atom $`g_0=1_{\{x\}}/d_x`$ such that

```math
       1/d_x\ge\|\Pi g_0\|_2^2\ge m^{\nu/2}/M.
```

Hence its volume is at most s. In this *single* insertion search freeze I and K. Run [A, §6], with heat step at energy above $`\beta`$, otherwise the threshold test and integer subtraction. For the p of (5), the restricted heat bound [A, (5)] is $`1+C\delta^{a/(1+a)}`$ by the same row and column interpolation. It gives bounded p-norm for N steps by (6). The unrestricted bound is still 2. The threshold selection [A, (15)] needs $`(\sqrt\beta+\sqrt\delta)/\theta=o(1)`$. The subtraction argument works uniformly for $`1<p\le2`$: its only relative error besides $`O(L^{-10})`$ is $`O((2/L^{10})^{(3-p)/2}(20L)^{(p-1)/2})`$. Thus unless an insertion succeeds the squared 2-norm falls by at least a fraction $`\beta/3`$ at each step. Before truncation both moves preserve $`\Pi g`$. By [A, (14)] the total change to the projection norm due to all truncations is bounded by

```math
  4N s^{1/2-1/p}
       \le C M^{-1/2}m^{\nu/8+2a+a^2/1000}
       =o\big(M^{-1/2}m^{\nu/4}\big).
```

Here $`1/p\ge1-a`$. Since $`\beta N\gg L`$, the two norm requirements contradict each other if no insertion succeeds.

This proves Lemma 3. In contrast to the static proof in [A], no assumption on current area rank is made in the maintenance procedure. $`\square`$

## 4. Reading the witnesses backwards

Initialize on the full list. Run maintenance. Take the largest remaining index i, recording the current state just before removing i as an arbitrary deletion. Restore the conclusion of Lemma 3 and continue, always taking the largest remaining index until none remains. Call the indices removed by us, rather than at the expense of maintenance, the **tested** indices. Their number is $`t-o(t)`$.

At each test write $`E=E_I=K\oplus H`$ with $`H=E_I\cap K^\perp`$. The witness (2), restricted to I, is the unit vector at i since $`I\subseteq[i]`$. It is a sum of the restrictions to I of vectors from

```math
              F,\qquad W(K\wedge E),\qquad W(\textstyle\bigwedge^2 H).
 \tag{8}
```

The spaces in (8) are allowed to vary. We claim there is a **single** space of dimension $`o(t)`$ in $`\mathbb R^t`$ whose restrictions at these times contain all the required vectors.

First F costs at most $`3m=o(t)`$. For the middle term, give each mark with original sign u on U a permanent space of dimension at most $`\#U`$, as follows. On any triple that u meets in two opposite entries, cycle them to the first two slots and put

```math
                          u_x (z'_x+z'_y)
```

there for an arbitrary function $`z'`$ on U. Put zero elsewhere. Use all t coordinates in this definition, including those no longer present when u was created. At any later test, u is exact on I. For a recorded restriction w of u and any $`f\in E`$, $`W(w\wedge f)`$ on I lies in the restriction of this permanent space: take $`z'`$ equal to f on the support of w and zero elsewhere in U. In fact w, being exact, keeps either both opposite entries or neither, and the area is invariant under cycling because w and f satisfy the equation. One permanent space therefore pays for all recorded signs of this mark at every later test. Their total dimension is $`o(t)`$ by Lemma 3.

For the last term put $`h=\lceil m^{\nu/2}\rceil`$, and write $`H_i,E_i,K_i`$ for the spaces at successive tests in **time order**, now numbering tests rather than using original clause numbers. For consecutive tests we have

```math
  E_i\subseteq E_{i+1},\qquad K_i\subseteq K_{i+1},\qquad
  H_{i+1}\cap E_i\subseteq H_i.
```

Thus the number of new directions of $`H_{i+1}`$ relative to $`H_i`$ is at most $`\dim E_{i+1}-\dim E_i`$, even if old directions disappear. Adding the exterior square of the next space to the span of previous exterior squares costs at most h times this number: start with a basis of the intersection and extend it. The first square costs at most $`h\dim E_1`$ as well. Telescoping, the span of **all** these exterior squares has dimension at most $`hm=o(t)`$. Applying W cannot increase this.

This proves the claim. At each test we can now choose a vector in the single space with entry one at the tested index and zero at all indices tested later in time, since those are still present. These vectors are triangular and independent. This contradicts the dimension bound.

For the quantitative estimate start at size n and set

```math
                   \nu=10^4\sqrt{\log\log\log n/\log\log n}.
```

If the original list has length $`> n^{1+2\nu}`$, the maximizing subsystem has $`m\ge n^\nu`$ for large n, by the initial quadratic bound. Since $`J=O(\nu^{-2})`$, the definitions give

```math
 \log(1/\kappa_0)
      =J\log(10^5/a)+\log(10^9/a^2)
      \le(0.003+o(1))\log\log n .
```

In particular $`\kappa_0\log m\ge(\log n)^{0.9}`$ eventually. This absorbs all fixed powers of $`L,J,1/\kappa_0,1/a`$ in the estimates, just as in [A, §7]. The contradiction proves (3), and hence (1).
