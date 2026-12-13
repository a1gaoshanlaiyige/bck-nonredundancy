# A volume-two face and the normality of cyclotomic polytopes

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.*

**中文导读。** 在 $105$ 阶圆分多面体中，选出 $26$ 个顶点。它们线性无关，但把它们加起来再除以二，竟然还是格点。这个点位于多面体的 $13$ 倍中，却不能拆成 $13$ 个原多面体的格点之和。关键是这 $26$ 个顶点恰好构成一个面，因而不能换用别的顶点来补救。同一构造判定了所有阶的整分解性。

## 1. Statement

For $m\ge2$ put $M_m=\{\exp(2\pi i j/m):0\le j<m\}$ and $L_m=\mathbb Z[\exp(2\pi i/m)]$. The cyclotomic polytope

$$
              C_m=\operatorname{conv}(M_m)
                   \ \subset\ L_m\otimes_{\mathbb Z}\mathbb R
$$

has dimension $\varphi(m)$. We use exactly the stated steps, not their negatives unless already present. A lattice polytope $C$ has the **integer decomposition property** (is **normal** here) if every lattice point of $kC$ is a sum of $k$ lattice points of $C$ for every integer $k\ge1$. A failure at a point is called a hole in degree $k$.

**Theorem.** $C_m$ is normal if and only if at most two distinct odd primes divide $m$. Otherwise, for every choice of three distinct odd prime divisors $p<q<r$ there is a simplex face of normalized volume two with $2h$ vertices, where

$$
                   h=pqr/8+O(p).                                \tag{1}
$$

The half-sum of its vertices is a hole in degree $h$. In fact, on the dilate of this face by any integer $k\ge h$ there are exactly

$$
                    \binom{k+h-1}{2h-1}                          \tag{2}
$$

holes in degree $k$. The half-sum, homogenized with last coordinate $h$, is indecomposable even in the semigroup of **all** lattice points of the cone over $C_m\times\{1\}$.

For $m=105$ and $210$ the construction gives $h=13$. This is a witness, not an assertion of minimal degree. As $p$ tends to infinity and $m=pqr$, the degree in (1) is asymptotic to $\dim(C_m)/8$.

The positive cases are due to Beck and Hoşten [BH, Lemma 11 and Theorem 13]. Their remark following Theorem 13 deals with failure of total unimodularity for three or more odd prime factors. That failure alone need not imply failure of normality: a bad minor need not lie on an exposed face. The task below is to expose a specific simplex with a lattice defect.

## 2. The labels and the parity

Begin with $m=pqr$. Index the steps by triples of individual indices on axes of lengths $p,q,r$, using the product of the corresponding prime-order roots. The lattice is the tensor product of the three prime lattices: dropping the last index on each axis gives a spanning family by the prime relations, and its cardinality is the degree. On each axis the sole relation is the sum of its vectors. Consequently:

- A real array on the triples is the array of values of a linear functional if and only if its sum along every coordinate line is zero.
- For coefficients in any abelian group $G$, a relation among the steps in $L_m\otimes_{\mathbb Z}G$ is an array of the form $f(i,j,k)=a(i,j)+b(i,k)+c(j,k)$. Indeed, the coefficient in the basis obtained by dropping the last index on each axis is the corresponding alternating threefold difference anchored at the last indices. Its vanishing expresses the array as a sum of functions each missing an axis. The converse follows from the prime relations.

Use the group $K=\mathbb F_2^2$ with elements numbered $0,1,2,3$ by binary notation, and write $\oplus$ for its addition. Colour the first axis by $1,2,3$, choosing group sizes $(n_1,n_2,n_3)$ as equal as possible with $n_2=n_3$. Thus $n_1$ is odd, and $1/5\le n_1/p\le3/7$. Put $n_0=0$.

Write $q=4a+\epsilon$, $r=4b+\delta$ with $\epsilon,\delta\in\{-1,1\}$. Colour the second and third axes by all of $K$, with counts

$$
     y_j=a+\epsilon\,\mathbf 1_{j=0},\qquad
     z_k=b+\delta\,\mathbf 1_{k=v},\qquad
     v=\begin{cases}0&a+b\text{ even},\\ 1&a+b\text{ odd}.\end{cases}
$$

All counts are positive. In expressions involving colours write $i,j,k$ for the colours rather than the individual indices. Mark the set $F$ of all steps with

$$
                             i=j\oplus k.                        \tag{3}
$$

Its size is

$$
 |F|=\sum_{i=1}^3 n_i\sum_{j\in K}y_j z_{j\oplus i}
     =p(4ab+a\delta+b\epsilon)+\epsilon\delta n_v
     =p(qr-\epsilon\delta)/4+\epsilon\delta n_v.                \tag{4}
$$

It is even by the choice of $v$, and $h=|F|/2$ satisfies (1). In particular the colour sizes for $3,5,7$ are $(1,1,1)$, $(2,1,1,1)$ and $(2,1,2,2)$, giving $26$ marked steps.

## 3. A rigidity calculation on four colours

We claim that every relation with coefficients in $G$ supported in $F$ is constant on $F$, with common value $\tau$ satisfying $2\tau=0$, and that every such choice works.

First, repeated indices of the same colour can be identified. For two first-axis indices of the same colour $i$, subtract their slices. By §2 the difference is $u(j)+w(k)$ on individual indices. It vanishes whenever $j,k$ have the same colour. Thus $u$ and $-w$ come from one common function on $K$. This function agrees also on pairs of colours whose difference is not $i$, since both entries there are unmarked. Those edges connect $K$, so the difference vanishes. For two second-axis indices of the same colour $j$, the difference has form $u(i)+w(k)$. At third colour $j$ it vanishes for every $i$, so $u$ is constant. At any third index at least one first colour is unmarked, giving zero again. The third axis works identically.

In the reduced $3$-by-$4$-by-$4$ table subtract slice $3$ from slices $1,2$. Each difference has the form

$$
          f_i(j,k)-f_3(j,k)=u_i(j)-u_i(k),\qquad i=1,2,           \tag{5}
$$

since it is zero on the diagonal. On the edges of difference $1$, $u_2$ is constant; on those of difference $2$, $u_1$ is constant. Subtracting constants, the two functions are therefore the first and second binary digits multiplied by respective increments $\tau_1,\tau_2$, with the first digit the units bit. On edges of difference $3$ the function $u_1-u_2$ is constant on each edge. The pairs $(0,3)$ and $(1,2)$ give $\tau_1=\tau_2$ and $\tau_1=-\tau_2$. Formula (5) and the zero entries now force the claim. Conversely these digit functions give (5) for the claimed table, which is thus a relation by §2.

In particular $G=\mathbb R$ gives real linear independence. Taking $G=\mathbb R/\mathbb Z$ shows that linear combinations of the marked steps belong to the lattice precisely when their coefficients are all integers or all half-integers congruent to $1/2$ modulo one. This proves the index-two assertion in their linear span. Since $|F|$ is even, homogenizing the marked vectors by appending $1$ does not change this index. Hence their simplex has normalized volume two in the affine lattice: subtract one homogenized vector from all the others and split off its last coordinate.

## 4. Exposing the marked simplex

We construct a functional that equals $1$ on $F$ and lies **strictly between** $-1$ and $1$ elsewhere. The strict lower bound will allow adjoining the prime $2$.

Write $X_i=n_i/p$, $Y_j=y_j/q$, $Z_k=z_k/r$. It is enough to find a table $U$ on the colours with the three pair margins of the product $X_iY_jZ_k$ such that

$$
       U_{ijk}=0\quad(i=j\oplus k),\qquad
       0<U_{ijk}<2X_iY_jZ_k\quad(i\ne j\oplus k).                \tag{6}
$$

Indeed, put $A=1-U_{ijk}/(X_iY_jZ_k)$ on every individual cell with those colours. The pair margins give zero line sums, so $A$ is a functional by §2, exposing exactly $F$.

Here is a finite rational construction of (6). The distinguished probabilities $X_1,Y_0,Z_v$ lie in

$$
           [1/5,3/7],\qquad [1/7,2/5],\qquad [1/7,2/5]
$$

respectively, with all nondistinguished probabilities equal on each axis. For instance $(a+\epsilon)/(4a+\epsilon)$ has its two extremal values at $q=7,5$. Both the desired margins and the entrywise upper bounds are affine in each of the three parameters separately. Thus it suffices to give tables at the endpoints and interpolate by the product of the three convex weights. It is enough for one endpoint used with positive weight to have all inequalities strict off $F$.

Let $A_0,B_0,C_0\in\{0,1\}$ denote the three endpoint choices, low then high. We can assume $B_0\le C_0$: interchanging the last two axes and translating both colours by $v$ preserves (3) and restores the distinguished colours. The certificate below gives all twelve tables. All entries are in the closed interval in (6), with strict inequalities off $F$ except possibly in these cases:

- $v=0$ and $B_0=C_0=1$;
- $v=1$, $A_0=1$ and $B_0\ne C_0$.

In the first case the actual $r$ is greater than $5$, so $Z_v$ has positive weight on the low endpoint. In the second case either $X_1<3/7$, or $p=7$ and both $q,r$ exceed $7$, so both remaining probabilities are strictly interior. In every case a strict table is used with positive weight. This proves (6).

**Integer certificate.** Use unnormalized endpoint vectors $X,Y,Z$ as in the code. The entries checked are $8(\sum X)(\sum Y)(\sum Z)$ times the desired probability table. Each row of data gives the second slice in row-major order, omitting the four marked cells. Swapping colours $2,3$ gives the third slice and the remaining margin gives the first. The verification uses only integer arithmetic, not an optimization solver.

```python
from itertools import product

data = [
 [13,40,59,40,57,127,127,17,80,59,80,85],
 [29,20,63,80,29,115,63,55,106,115,54,55],
 [29,20,31,80,31,49,61,41,58,115,22,23],
 [13,40,27,40,57,63,127,1,32,59,48,53],
 [60,40,60,40,12,28,28,32,20,60,20,0],
 [29,80,51,20,29,31,51,19,10,31,30,19],
 [27,56,29,56,111,57,57,55,112,29,112,83],
 [55,28,29,112,55,57,29,69,126,57,98,69],
 [43,28,9,112,31,17,53,45,62,69,50,41],
 [16,56,8,56,88,16,80,32,48,40,64,56],
 [52,56,52,56,4,20,20,32,28,52,28,0],
 [21,112,27,28,21,31,27,23,30,31,26,23],
]
I = range(1,4)
J = range(4)
D = [[1,2,2,2],[2,1,1,1]]
flip = [0,1,3,2]
cases = [(a,b,c,v) for a,b,c,v in product(range(2), repeat=4) if b<=c]
assert len(data)==len(cases)
for row,(a,b,c,v) in zip(data,cases):
    X = [0,1+2*a,2,2]   # index 0 ignored
    Y = D[b]
    Z = [D[c][k^v] for k in J]
    it = iter(row)
    B = {(j,k):0 if j^k==2 else next(it) for j,k in product(J,J)}
    U = {}
    for j,k in product(J,J):
        U[2,j,k] = B[j,k]
        U[3,j,k] = B[flip[j],flip[k]]
        U[1,j,k] = 8*sum(X)*Y[j]*Z[k] - U[2,j,k] - U[3,j,k]
    strict = True
    for i,j,k in product(I,J,J):
        t = U[i,j,k]
        h = 16*X[i]*Y[j]*Z[k]
        assert sum(U[l,j,k] for l in I)==8*sum(X)*Y[j]*Z[k]
        assert sum(U[i,l,k] for l in J)==8*X[i]*sum(Y)*Z[k]
        assert sum(U[i,j,l] for l in J)==8*X[i]*Y[j]*sum(Z)
        if i==j^k:
            assert t==0
        else:
            assert 0<=t<=h
            strict = strict and 0<t<h
    if not strict:
        assert (b==c==1 and v==0) or (a==1 and b!=c and v==1)
```

## 5. Passing to all multiples and counting the holes

For an extra prime $s$ append an axis with slices $A,-A/(s-1),\ldots,-A/(s-1)$. The line sums stay zero. Take all extra odd primes first and the prime $2$, if needed, last. Thus the maximum $1$ occurs exactly on $F$ in the first slice of every extra axis, including the last. The marked vectors remain in a lattice direct summand since each new first index can be included in a prime basis.

For nonsquarefree $m$, write $n=\operatorname{rad}(m)$. Grouping exponents modulo $m/n$ and using $\varphi(m)/\varphi(n)=m/n$ exhibits $L_m$ as the direct sum of $m/n$ rotated copies of $L_n$, with steps the union of their separate step sets. Extend the functional from one summand by zero elsewhere. Again exactly the marked steps maximize it, and the lattice calculation in §3 is unchanged.

Finally $C_m\cap L_m=M_m\cup\{0\}$. In the Euclidean norm whose square is the average squared modulus over all embeddings, the steps have norm one, and any nonzero lattice vector has norm at least one by the arithmetic-geometric mean inequality and its nonzero integral field norm. Strict convexity gives the assertion.

Let $x$ be the half-sum of the $2h$ marked steps. It is integral by §3. On the degree-$k$ dilate of the exposed face, any decomposition into $k$ lattice points must use only marked steps, by evaluation of the functional. Each point has a unique nonnegative expansion in these steps with coefficient sum $k$. Section 3 therefore describes the holes there precisely as

$$
        x+\sum_{v\in F} a_v v,\qquad a_v\in\mathbb Z_{\ge0},
                     \qquad \sum_{v\in F}a_v=k-h .
$$

This gives (2). Even a decomposition of $(x,h)$ into two nonzero lattice points of the full cone would stay on the face. Both smaller degrees would force integral coefficients, contradicting the half-coefficients of $x$. This proves the theorem.

**Reference.** [BH] M. Beck and S. Hoşten, [*Cyclotomic polytopes and growth series of cyclotomic lattices*](https://arxiv.org/pdf/math/0508136), Math. Res. Lett. 13 (2006), 607–622. See the preprint, pp. 6–8, especially Lemma 11, Theorem 13 and the following remark; p. 14 discusses the role normality of $C_{105}$ would have played in a proposed route to the coordinator-polynomial question. The proof here concerns integer decomposition and does not infer anything about the coordinator polynomial solely from failure of normality.
