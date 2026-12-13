# An entire interval of Tate source powers over one endomorphism field
## Geometrically simple varieties, flat cyclic convolution and simultaneous principal polarizations

> **导读**　把维数和有限基域固定，连有理自同态代数也固定。每个簇在原域只用一次幂，二次扩域后却能分别需要一、二、三、……直到维数平方根量级的每个整数。对任意奇数 n>1 还能指定跳跃恰好发生在与 n 不互素的扩域次数。本文为研究稿，未经同行评议。

How much can extending a finite field raise the number of copies of an abelian variety needed to generate its arithmetic Tate classes? The [general upper bound](quadratic-extension-amplification.md) is of square-root order in the dimension, relative to the original number of copies. We realize **every integer in an interval of that order** starting from one copy. The varieties can all be geometrically simple, with a common base field and even a common endomorphism algebra. Their distinct Frobenius roots never coalesce.

For $X/\mathbf F_Q$ in characteristic p let $J_t(X)$ be the least positive integer j for which the arithmetic Tate classes on $X,\ldots,X^j$ generate those on every self-power after extension to $\mathbf F_{Q^t}$. Use rational $\ell$-adic cohomology, $\ell\ne p$, and allow linear combinations, cup products, and pullbacks and pushforwards by homomorphisms over this same field. Intermediate powers are unrestricted. Arbitrary correspondences are not given as inputs.

**Theorem.** Let n be 2 or any odd integer greater than one. Define

```math
D_2=8,\qquad D_n=n^2\varphi(n)\quad(n\text{ odd}).
```

Fix any prime p, including primes dividing n. For every sufficiently large m coprime to n put $g=D_n m$. There is a finite field $\mathbf F_Q$ of characteristic p and a Galois CM field K of degree $2g$ for which the following holds simultaneously for all integers

```math
1\le j\le c_n\sqrt g
```

with a positive constant depending only on n. There are ordinary geometrically simple principally polarized varieties $X_j/\mathbf F_Q$ of dimension g with

```math
\begin{split}
   \operatorname{End}^0_{\mathbf F_Q}(X_j)
      &=\operatorname{End}^0_{\overline{\mathbf F}_Q}(X_j)\simeq K,\\
   J_t(X_j)&=\begin{cases}1&\gcd(t,n)=1,\\ j&\gcd(t,n)>1.\end{cases}
 \end{split}                                                         \tag{1}
```

K is the Frobenius splitting field of each variety; its group is a direct product of $C_m$ and a fixed metabelian group depending only on n. Every geometric homomorphism between powers of a given $X_j$ is already defined over the base field. The $X_j$ for different j are pairwise geometrically nonisogenous. For each admissible pair $n,m$, the simultaneous assertion can also be realized over the prime field for a positive-density set of primes.

**In particular**, for every fixed extension degree $t>1$ and p, take n to be a prime divisor of t. On a set of dimensions of positive natural density the largest possible $J_t/J_1$ even for single ordinary geometrically simple principally polarized varieties in characteristic p is $\asymp_t\sqrt g$. The upper bound is [the general estimate](quadratic-extension-amplification.md), §§1–2, and the lower bound realizes a whole interval, not just a single large value. Equivalently, taking the maximum in dimensions at most G gives order $\sqrt G$. We make no such claim in every exact dimension. Taking n to be the product of any prescribed odd primes makes the jump occur over exactly the extensions divisible by at least one of those primes. These are results in invariant cohomology, not statements about the algebraicity of individual classes.

Here are two explicit ranges, proved in §8. In dimension $524\,296$, the quadratic jump can take each value from 1 through 32. In dimension $1\,179\,666$, the cubic jump can take each value from 1 through 16. In each dimension a single field and a single endomorphism algebra suffice for the whole indicated range.

### How the construction works

Earlier [cubic](geometrically-simple-cubic-amplification.md) and [quadratic](geometrically-simple-quadratic-all-characteristics.md) examples made distinct additive frequencies compulsory in different rows, using order m labels per row. Here a row has a fixed number of labels. Its signal has a residue, common to all rows. When that residue vanishes, elementary integral operations of width one generate the relations. When it can be nonzero, every row is active. To prevent cancellation, we put a sign polynomial on the cyclic row index and keep all its nonconstant Fourier values large. Its constant Fourier value is a separate dial: it sets the required integer width exactly. The final step makes principal polarizations possible for all settings of the dial over one field.

## 1. A sign polynomial with prescribed sum

Write $C_m=\mathbf Z/m$. Use a polynomial

```math
F(Z)=\sum_{e\in E}\sigma_e Z^e,\qquad
         \sigma_e\in\{1,-1\},\qquad
         H=F(1)>0,\quad R=\min_{\rho^m=1,\ \rho\ne1}|F(\rho)|.
```

The support E is an interval of consecutive indices omitting a bounded number of indices from $0,\ldots,m-1$. Write $(F*b)_k=\sum_{e\in E}\sigma_e b_{k-e}$ for cyclic convolution. For a complex row vector b of mean a, Fourier diagonalization gives

```math
\frac1m\sum_k|(F*b)_k|^2
          \ \ge\ H^2 |a|^2+R^2\frac1m\sum_j|b_j-a|^2.                 \tag{2}
```

**Tuning lemma.** For all large m, every positive integer $H\le c\sqrt m$ of the parity of $|E|$ is possible with $R\ge c\sqrt m$, for some absolute $c>0$ when at most four entries are omitted.

Start with a flat Littlewood polynomial of degree $|E|-1$ from [Balister, Bollobás, Morris, Sahasrabudhe and Tiba, Theorem 1.1](https://annals.math.princeton.edu/2020/192-3/p06), shifted to E and negated if necessary. Its sum $H_0$ is positive and its modulus on the whole circle is between $c_0\sqrt m$ and $C_0\sqrt m$ for fixed positive constants. Reverse $k=(H_0-H)/2$ of the positive signs, choosing them uniformly without replacement. At a nontrivial m-th root $\rho$, the sum of $\rho^e$ over **all** positive positions is $O(\sqrt m)$: twice this sum is the original polynomial plus the sum over E, the latter bounded by four. Thus the expected change at each such root is $O(1)$ since $k=O(\sqrt m)$ and there are at least $|E|/2$ positive signs.

For completeness, when $k>0$, reveal the selected positions in order. For the real part of their sum at a fixed root the conditional-expectation martingale has steps bounded by two. Indeed with L positive positions originally, step i is $(L-k)/(L-i)$ times the difference between the sampled value and the previous remaining mean. Conditional convexity on $[-2,2]$ bounds its exponential moment at u by $\cosh(2u)\le\exp(2u^2)$. Iteration and optimization bound the two-sided tail at v by $2\exp(-v^2/(8k))$. The same applies to imaginary parts. Taking $v=\sqrt{8k\log(8m)}$ and a union bound over the roots shows we can keep all changes $O(1+v)=o(\sqrt m)$. This proves the lemma with any sufficiently small c. The case $k=0$ needs no adjustment.

## 2. A fixed group and one field for all the varieties

The following field construction works for composite n as well. Let

```math
(d,a)=\begin{cases}
(4,1)&n=2,\\
(n,2)&n\text{ odd},
\end{cases}
\quad \theta=\exp(2\pi\mathrm i/d),\quad \Delta=(\mathbf Z/d)^\times,
\qquad G^+=((\mathbf Z/d)^a\rtimes\Delta)\times C_m
```

with scalar multiplication action. Thus $|G^+|=g$, and $\theta^2$ has order n. We realize a Galois CM field K with group $G^+\times\langle\iota\rangle$, where $\iota$ is complex conjugation. The action of $G^+$ on $\theta$ is by the indicated multiplier in $\Delta$, and a chosen decomposition group B over p lies inside $\Delta$. In particular the splitting group is metabelian.

Take $M=\mathbf Q(\sqrt{-\eta})$ for a prime $\eta\equiv-1\bmod8p$ away from p and d. Then p splits in M and $M\cap\mathbf Q(\theta)=\mathbf Q$. Put $L=M\mathbf Q(\theta)$. Choose a elements $z_i=u_i/\bar u_i$ of M having norm one, as follows. For each i choose a fresh rational prime split completely in L. At the two primes in M above it prescribe valuations one and zero for $u_i$, and zero for the other $u_j$. At both primes over p require every $u_i$ sufficiently close to 1. These conditions follow by weak approximation. At a chosen embedding over p we can thus take $y_i^d=z_i$ with $y_i\in\mathbf Q_p$, even if $p\mid d$, by taking the congruences deep enough.

By the indicated valuations the classes of the $z_i$ freely generate a copy of $(\mathbf Z/d)^a$ in $L^\times/L^{\times d}$. By [Kummer theory](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=75) adjoining the $y_i$ gives the full translation group. The multipliers fixing M lift by fixing each $y_i$: all monomials with exponents between 0 and $d-1$ form a basis. Complex conjugation takes $y_i$ to $y_i^{-1}$ and $\theta$ to $\theta^{-1}$, so commutes with both translations and multipliers. This gives a normal CM field with the desired direct product before adjoining $C_m$. The decomposition group fixes M and the chosen $y_i$, hence lies in the stated multiplier group.

Adjoin a real cyclic field of degree m split at p, of fresh prime conductor split in $\mathbf Q(\mu_{2m},p^{1/m})$ away from all previous ramification. Indeed that conductor is $1\bmod2m$, with p an m-th power modulo it, giving both properties. Its nontrivial subfields ramify at that conductor, ensuring disjointness. This completes K.

**Signs and slopes.** Consider any finite list of functions $\mathcal S:G^+\to\{1,-1\}$, invariant under right multiplication by $\Delta$, all having the same value at the identity. For each function assume its g left translates are distinct even up to sign. We show that they can all be realized in the following manner over one field.

At the chosen prime $\mathfrak P$ of K above p the contracted prime of $K^B$ has completion $\mathbf Q_p$. Take a positive power of that prime with generator $\gamma\in K^B$ of norm $p^f$, positive because $K^B$ is CM. For each function put

```math
\beta=\prod_{\substack{uB\in G^+/B\\\mathcal S(u)=1}}u\gamma
       \prod_{\substack{uB\in G^+/B\\\mathcal S(u)=-1}}u\bar\gamma,
 \qquad \alpha=\theta\beta^b,\qquad Q=p^{fb}.                         \tag{3}
```

The positive integer b will be common to all functions. The product $\beta\bar\beta$ is the norm from $K^B$, namely $p^f$. The contracted prime has just one prime above it in K, with the full ramification index at p. Thus the normalized slopes of $\alpha$ at the primes $uB$ are $(1+\mathcal S(u))/2$, with complementary slopes at the opposite primes. The oriented conjugates $u\alpha,\ u\in G^+$, have precisely the translated sign patterns $\mathcal S(u^{-1}\cdot)$.

Consequently $\mathbf Q(\alpha^t)=K$ for every positive t. By the [ordinary Honda–Tate criterion](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5) the class is simple ordinary of dimension g, with root multiplicities one. Continued full degree under all powers gives geometric simplicity. Every geometric homomorphism of powers is defined over a finite extension and so preserves the first-cohomology eigenspaces, which have not merged. By faithfulness and descent it is defined over the original field. By [Tate's theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) the rational endomorphism algebra has dimension $2g$, the dimension of the centralizer with simple spectrum, so equals the embedded field K.

## 3. Simultaneous polarization and the signed lattice

Put $z_{\mathcal S}=\beta/\bar\beta$ for the numbers of (3). Their valuations at $\mathfrak P$ are a **common nonzero integer** because the identity signs agree. We need a Kummer automorphism treating all these numbers alike.

In the tower $K_\infty=K(\mu_{n^\infty})$ choose an automorphism $\tau$ over K acting by $1+n^A$ on the indicated roots of unity for a sufficiently large fixed $A\ge2$. Its closed cyclic subgroup is open: the cyclotomic image is open, and at each prime dividing n the powers of $1+n^A$ generate $1+n^A\mathbf Z_r$ locally at that prime r, by the usual valuation of powers near one. The Chinese remainder theorem makes these approximations simultaneous. Let $K_*$ be its fixed field in the tower, a finite extension of K.

For all sufficiently large h we have

```math
\prod_{\mathcal S}z_{\mathcal S}^{a_{\mathcal S}}\in
                 K(\mu_{n^h})^{\times n^h}
       \quad\Longrightarrow\quad n\mid\sum_{\mathcal S}a_{\mathcal S}.
                                                                         \tag{4}
```

Indeed if y is an indicated root in the tower, $\tau y/y$ is a root of unity of order dividing $n^h$. Multiplying y by a suitable root of unity in the tower kills this ratio by extraction of an $n^A$-th root. The modified y belongs to $K_*$ and its $n^h$-th power is the same product times a root of unity. At a fixed prime of $K_*$ above $\mathfrak P$, this forces $n^h$ to divide a fixed nonzero integer times the exponent sum. This implies (4), uniformly in the exponents.

By (4) sending each class of $z_{\mathcal S}$ to $\theta^2$ defines a character of the subgroup generated by those classes modulo $n^h$-th powers. By Kummer duality there is an automorphism over $K(\mu_{n^h})$ sending all $y_{\mathcal S}=z_{\mathcal S}^{1/n^h}$ to $\theta^2y_{\mathcal S}$. Compose it on the right with complex conjugation, which takes each root to its inverse. Extend to a normal closure. Choose a rational prime q away from p and d and a prime over it with this exact Frobenius by [Chebotarev](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=173). The restriction to K is complex conjugation, $q\equiv-1\bmod n^h$, and simultaneously

```math
z_{\mathcal S}^{(q+1)/n^h}=y_{\mathcal S}^{q+1}
                    \equiv\theta^{-2}.
```

Set $b=(q+1)/n^h$. Then all $\alpha/\bar\alpha\equiv1$ at that prime. The prime below in $K^+$ is inert in K and divides each $\alpha-\bar\alpha$. By [Howe, Theorem (1.1)](https://arxiv.org/pdf/2001.05111#page=2) each isogeny class contains a principally polarized representative over $\mathbf F_Q$. We raised the untwisted numbers, not the twists, to the common power b.

**Prime fields.** Now keep K and the signs fixed and vary the characteristic. Choose an odd rational prime q away from d with Frobenius $\iota$, and a prime $\mathfrak q$ above it. The primes over q are indexed freely by $G^+$. Choose an integral element in K congruent to $\theta^{-\mathcal S(1)}$ at $\mathfrak q$ and to 1 at all others. In the [ray class group](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=14) for the product of these primes take the class of its ideal. There is a positive-density set of rational primes p split completely in K with a prime in this ray class: extend the associated Artin element over K to the normal closure of the ray class field and apply Chebotarev, selecting the indicated conjugate. That prime has a generator $\gamma$ with the chosen congruences. Take $B=1,\ f=b=1$ in (3). Only the identity factor can have nontrivial residue at $\mathfrak q$, so all $\alpha\equiv1$ there. The same inert-prime criterion applies over $\mathbf F_p$.

**Signed lattice.** We use the [signed-count criterion](quadratic-extension-amplification.md), §1. An integral vector z has one coordinate per oriented root, the difference of its count and the count at its conjugate. Its total must be even, and the product of the normalized roots raised to the indicated counts and then to the t-th power must be one. The least positive integer bounding the maximum absolute coordinate, called width, of generators of this lattice is $J_t$.

After extending coefficients to split Frobenius, these are the conditions on Tate wedges. Homomorphism pullbacks preserve the signed counts, cups add them, and pushforwards preserve them by duality since top wedges are balanced. Conversely Tate's theorem gives the full space of blockwise linear maps on first cohomology after linear extension, and integral homomorphisms are Zariski dense in that span. Thus exterior pullbacks by arbitrary block maps lie in the linear span of actual pullbacks. A generator and its negative both occur at the indicated width because multiplicities are one. Place their wedge factors disjointly on a large power, and add balanced pairs from the first power to obtain a desired wedge plus full top wedges on extra copies. Such placement is possible because the differences agree and adding enough whole top wedges makes both target counts dominate the available counts in every pair. Project away the extra factors. Equality of spans descends to the original coefficient field.

In (3) the valuation equations are

```math
\sum_{u\in G^+}z_u\mathcal S(u^{-1}\cdot)=0.            \tag{5}
```

They imply even total by reduction modulo two. For each coset, the exponents of $u\gamma$ and $u\bar\gamma$ in the untwisted product are both half the total, canceling the normalization exactly. Thus (5) needs only one further condition:

```math
\left(\prod_u(u\theta)^{z_u}\right)^t=1.       \tag{6}
```

## 4. Odd n: two margins of an integer table

Write $A=\mathbf Z/n$, $d=n,\ \Delta=A^\times$. A label $(h,c,b;j)\in G^+$ acts by left translation on functions on $G^+/\Delta$. Explicitly, at $(x,v;k)\in A^2\times C_m$ the substituted input is

```math
((x-h)/b,\ (v-c)/b;\ k-j).
```

Call v the vertex and k the row. The vertex vector $[u]$ is all ones except at u, where it is minus one. Use $E=\{4,\ldots,m-1\}$, and the following signs at $(x,\cdot;e)$:

* At $e=0$ use $[x]$.
* At $e=1,2$ use respectively $[1]$ and $-[1]$.
* At $e=3$ use the constant vertex vector, all negative if $x=0$ and all positive otherwise.
* At $e\in E$ use $\sigma_e[1+x]$.

All identity signs are negative. Require

```math
R>4,\qquad R\ge\sqrt n\,H,\qquad
                    \gcd(1+H,n)=1.                                    \tag{7}
```

**Scalar equation.** Let the entry at $(h,c,b;j)$ be $z_{j,h,c,b}$. Then (5) implies

```math
\sum_{c,b}z_{j,h,c,b}=0\quad\text{for each }j,h.  \tag{8}
```

Indeed the vertex sum of the table depends on x only through the test $x=0$, so acts on those totals by ordinary convolution on $A\times C_m$. At any nontrivial additive x character and cyclic character $\rho^e$, its unnormalized transform is $-2n\rho^3$; at the trivial x character it is

```math
n(n-2)(1+\rho-\rho^2+\rho^3+F(\rho)).
```

The latter is nonzero by (7) for $\rho\ne1$, and by $H>0$ at 1. This proves (8). It also shows that two translates could coincide up to sign only by a difference at fixed j,h. After removing the common shifts, the affine substitution on vertices would have to fix both 0 and 1 by the first two rows at $x=0$. It is therefore the identity, also on x. The hypotheses of §2 hold.

**Two margins.** Work in the integral group ring $\mathbf Z[A]=\mathbf Z[T]/(T^n-1)$ and its augmentation ideal $I=(T-1)$. At fixed j,h define the row and column margins

```math
U_j(h)=\sum_{c,b}T^c z_{j,h,c,b},\qquad
         V_j(h)=\sum_{c,b}T^{c+b} z_{j,h,c,b}
                         \quad\text{in }I .                            \tag{9}
```

Indeed the entries are integers on a bipartite graph: an edge leads from c to $c+b$ precisely when b is a unit modulo n. Any two rows have a common permitted column. At each prime dividing n choose a residue avoiding the two forbidden residues, possible since n is odd, then apply the Chinese remainder theorem. The same holds for two columns.

Consequently the margins can be any two elements of I. An elementary difference $T^u-T^v$ in one margin with the other zero is realized in width one by using a common neighboring vertex. The kernel of the two margins is generated by signed simple cycles of width one: orient a flow by its signs and repeatedly subtract a directed cycle.

Define

```math
\widehat U_j=\sum_h T^{-h}U_j(h),\qquad
       \widehat V_j=\sum_h T^{-h}V_j(h),\qquad
       S_j=\sum_h V_j(h).
```

Then (5) is equivalent to (8) and

```math
S_j=\kappa\in I\ \text{independent of }j,\qquad
                 \widehat U_k=-(F*\widehat V)_k.                         \tag{10}
```

To see this, after (8) the constant vertex parts cancel. The exceptional vertex of $[x]$ after translation is $v=c+x-h$; that of $[1]$ is $c+b$; and that of $[1+x]$ is $c+b+x-h$. Thus in the group ring the exact equation is

```math
T^x(\widehat U_k+(F*\widehat V)_k)+S_{k-1}-S_{k-2}=0
                    \qquad(x\in A).
```

There is no nonzero T-invariant element in I: an invariant coefficient list is constant and has zero sum. Subtracting the equations at $x=1$ and $x=0$ proves (10). Working in the full integral group ring avoids any restriction to prime n.

**Arithmetic phase.** For $u=\sum u_i T^i\in I$ put

```math
\lambda(u)=\sum i u_i\bmod n .
```

This moment is unchanged by multiplication by T and its kernel is $I^2$, since modulo $I^2$ we have $T^i-1=i(T-1)$ and $n(T-1)=0$, while $\lambda(T-1)=1$. The exponent of $\theta$ at a cell in (6) before multiplying by t is $\sum b z_{j,h,c,b}=\lambda(V_j(h)-U_j(h))$ modulo n. Its sum over all cells is therefore $m(1+H)\lambda(\kappa)$, by (10). As m and $1+H$ are units modulo n, the arithmetic constraint is precisely

```math
t\lambda(\kappa)=0\text{ in }\mathbf Z/n,
             \qquad \lambda(\widehat V_j)=\lambda(\kappa)\text{ for every }j.
                                                                         \tag{11}
```

## 5. Odd n: exact width

We prove, under (7), that

```math
J_t=\begin{cases}
                 1&\gcd(t,n)=1,\\
                 \lceil H/(n\varphi(n))\rceil&\gcd(t,n)>1 .
               \end{cases}                                             \tag{12}
```

**The zero phase.** First impose $\lambda(\kappa)=0$. Changes of lifts of (9) have width-one generators by §4. The same holds for arbitrary changes of U with fixed $\widehat U_j$: move an elementary difference between two h slots with the compensating translation prescribed by $T^{-h}$. It remains to lift generators for V.

With $\kappa=0$, use within a single row an elementary difference $D=T^u-T^v$ in one h slot and its negative in a second slot. These generate all V with zero slot sum. The required correction to $\widehat U_k$ from (10) is a sum of two translated elementary differences, up to sign, in each of the high output rows. Assign the two terms to separate h slots, compensating for the $T^{-h}$ shifts. The output rows are disjoint from the input row. This gives width-one lifts.

To generate the remaining values $\kappa\in I^2$, in all rows take $V_j(1)=TD,\ V_j(0)=-D$, with other slots zero, using any elementary difference D. Then $\kappa=(T-1)D$ and $\widehat V_j=0$; no U correction is needed. These too have width-one lifts. Thus the full zero-phase lattice is generated at width one.

**A lower bound for every nonzero phase.** Suppose $\lambda(\kappa)\ne0$, and let M be the width of such a vector. Put $L=n\varphi(n)M$. Every coefficient of $\widehat U_j$ has absolute value at most L because there are n slots and $\varphi(n)$ choices of b per row margin entry. Each $\widehat V_j$ is a nonzero zero-sum integer vector by (11), so its squared Euclidean length is at least two.

Suppose $L<H$. Fix a coefficient of $\widehat V_j$, and write its values over the rows as integers $b_j$, with mean a and variance v. By (2), (7) and (10),

```math
1>a^2+(R/H)^2 v.
```

Since $b_j^2\ge |b_j|$, we have $v\ge |a|-a^2$. Now $|a|<1$, so division by $1-|a|$ gives $(R/H)^2 |a|<1+|a|$. Consequently

```math
(R/H)^2\,\frac1m\sum_j b_j^2
               <1-a^2+|a|(1+|a|)=1+|a|<2 .
```

Summing over all n coefficients gives average squared length less than $2n(H/R)^2\le2$, a contradiction. This proves $L\ge H$. Using only a total Euclidean norm bound, without the integer inequality in this argument, would lose the sharp constant.

**Filling the integer capacity.** Put $r=n/\gcd(n,t)$ when $\gcd(n,t)>1$, so $r\ne0$ in A. It suffices to add one vector of moment r to the zero-phase generators, since r generates the subgroup killed by t. Set $M=\lceil H/(n\varphi(n))\rceil$. We give the same table at each row j, so $S_j$ will automatically be constant. We want

```math
\widehat U_j=H(1-T^r),\qquad \widehat V_j=T^r-1.
```

Reindex the edges at h by $i=c-h$ and $v=c+b-h$. The allowed edges still have $v-i$ a unit. The desired equations prescribe the **aggregate** row and column sums on these edges across all h. We construct an aggregate table of entries of magnitude at most nM, in pairs of opposite entries. Splitting each pair across n slots with the same subdivision on its two edges gives physical width at most M and zero total in every slot, as required in (8). Distinct pairs will use disjoint edges.

Let $N_i$ be the set of neighbors of row i. Place H nonnegative units on the $\varphi(n)$ edges out of row 0 with at most nM on each. If r is a unit require at least one on edge $(0,r)$, which is possible since $H>0$. For each column $v\in N_0\cap N_r$ put the opposite entry at $(r,v)$. For each $v\in N_0\setminus N_r$ put the opposite entry at $(r,r-v)$; the involution $v\mapsto r-v$ bijects the two difference sets.

It remains to cancel the column imbalance of each difference pair. Choose a common neighbor row for v and $r-v$. This row cannot be 0 or r by the difference-set condition. Put opposite entries there to cancel the two column sums, except that if $v=r$ leave sums $+1,-1$ in columns r and 0 by canceling one unit less. If r is not a unit, columns 0 and r were untouched, so put $+1,-1$ there using any common neighbor row. The column pairs are disjoint, so no capacity is exceeded and no new row total is introduced. These are the prescribed margins. Undoing the shifts gives $\lambda(\kappa)=r$ by (11). This achieves the lower bound and proves (12).

## 6. The quadratic case: retain an integer instead of killing it

Now $n=2$ and $m\ge3$ is odd. The noncyclic part of $G^+$ is the dihedral group of order eight

```math
D=\langle r,S:r^4=S^2=1,\ SrS=r^{-1}\rangle .
```

On vertices in $\mathbf Z/4$, r adds one and S negates. Thus $S$ generates the multiplier group, acting on $\theta=\mathrm i$ by conjugation. Use $E=\{1,\ldots,m-2\}$, so H is odd. Require $R\ge H$.

Encode each vertex sign vector by

```math
P=\tfrac12(s_0+s_1+s_2+s_3),\quad
        P'=\tfrac12(s_0-s_1+s_2-s_3),\quad
        A=\tfrac12(s_0-s_2+\mathrm i(s_1-s_3)).
```

On $G^+/\langle S\rangle$ the table, indexed by e in $C_m$, is

```math
\begin{array}{c|ccc}
 e&P&P'&A\\\hline
 0&1&-1&1\\
 1\le e\le m-2&(-1)^{e+1}&(-1)^{e+1}&\mathrm i\sigma_e\\
 m-1&2&0&0
 \end{array}
```

These are signs since the sums on the even and odd pairs are $P+P',P-P'$ and the differences are $2\Re A,2\Im A$. The identity sign is positive.

Write $x_{j,u}$ and $y_{j,u}$ for the coefficients of $r^u$ and $r^u S$ at row j in (5). Both scalar encodings are independent of the choice of reflection or rotation: P is unchanged, while $P'$ is multiplied by $(-1)^u$. Their row polynomials are

```math
P'(Z)=-\frac{1-Z^{m-1}}{1+Z},\qquad
     P(Z)=P'(Z)+2+2Z^{m-1},
```

where the prime is a label, not differentiation. On m-th roots of unity, $P'$ vanishes only at 1 and P never vanishes: multiplying $P(\rho)$ by $\rho(1+\rho)$ gives $2\rho^2+3\rho+3$, whose two roots have modulus greater than one. Thus the scalar equations say exactly

```math
\sum_{u=0}^3(x_{j,u}+y_{j,u})=0,\qquad
    x_{j,0}+y_{j,0}+x_{j,2}+y_{j,2}=\delta
                 \quad\text{independent of }j.                         \tag{13}
```

The important point is that $\delta$ need not vanish. In a pair relation, however, the first equality would force a difference at the same row, so the second would force equal vertex parity. After removing the common shift a dihedral symmetry would have to fix 1 in the A entry at row zero, leaving only S besides the identity. It does not fix the imaginary entry at row one. Thus (5) has no pair relation and §2 applies.

Put

```math
\mathcal X_j=\sum_u\mathrm i^u x_{j,u},\qquad \mathcal Y_j=\sum_u\mathrm i^u y_{j,u},
 \qquad U_j=(\mathcal X_j+\mathcal Y_j)/2,\qquad V_j=(\mathcal X_j-\mathcal Y_j)/2,
```

where the script letters denote Gaussian integers. Both U and V have real and imaginary parts congruent to $\delta/2\bmod\mathbf Z$. Conversely these congruences suffice for an integral lift to (13). Indeed, for the real parts $a=\Re \mathcal X_j,\ b=\Re \mathcal Y_j$ we require two pairs of integers of differences a,b with total $\delta$. The analogous requirement for the imaginary parts has total $-\delta$. For width M the exact conditions on the real pair are

```math
|a|,|b|\le2M,\qquad |\delta|\le4M-|a|-|b|,                 \tag{14}
```

and likewise on the imaginary pair. To see this, a pair of difference a can have as sum any integer of parity a between $-2M+|a|$ and $2M-|a|$. The two intervals add, and the required parity follows from the congruences. Without a width bound only the parity matters. Changes of lift for fixed $\mathcal X_j,\mathcal Y_j,\delta$ are generated in width one by adding one to both entries of a pair and subtracting one from both entries of the other.

Rotation multiplies A by $\mathrm i^u$, whereas reflection conjugates before rotation. The A equation is therefore

```math
U=-\mathrm i F*V.                            \tag{15}
```

It preserves the congruences because H is odd. The total count is zero, and the exponent of minus one in the twist is the total reflected count. Modulo two it equals the real plus imaginary parts of $\sum_j\mathcal Y_j=-(1+\mathrm i H)\sum_j V_j$. Adding a Gaussian integer to the latter V sum makes no change to that parity because H is odd. Substituting $m\delta(1+\mathrm i)/2$ for the sum gives $\delta\bmod2$, since m is odd. Thus (6) imposes exactly

```math
t\delta\equiv0\bmod2.                 \tag{16}
```

## 7. Exact binary width and the simultaneous interval

For odd t the value $\delta$ is even. At $\delta=0$ every Gaussian integer array V is allowed; a unit at a single row corrects U by individual units in disjoint rows by (15). Condition (14) gives width one. Also $\delta=2,\ U=V=0$ lifts in width one. Together with changes of free lifts these generate the entire odd-t lattice.

For even t we claim

```math
J_t=\lceil H/4\rceil .                      \tag{17}
```

Any odd $\delta$ forces $|V_j|^2\ge1/2$ in every row. By (2), (15) and $R\ge H$, the mean of $|U_j|^2$ is at least $H^2/2$, while width M bounds each $|U_j|^2$ by $8M^2$. Hence $M\ge H/4$. For the upper bound take $\delta=1,\ V_j=(1+\mathrm i)/2$ in every row. Then $U_j=H(1-\mathrm i)/2$, and in each of the real and imaginary pairs the two absolute differences are $(H+1)/2,(H-1)/2$ in some order. For $M=\lceil H/4\rceil$ both are at most $2M$ and $4M-H\ge1$ because H is odd. Thus (14) gives a lift. This one vector and the preceding generators suffice; any generating set must now include an odd $\delta$. This proves (17).

To obtain (1), prescribe the following coefficient sum for each desired value j:

```math
H=\begin{cases}
       4j-3& n=2,\\
       n\varphi(n)(j-1)+1& n\text{ odd},\ m\text{ odd},\\
       n\varphi(n)(j-1)+n+1& n\text{ odd},\ m\text{ even}.
    \end{cases}                                                        \tag{18}
```

These choices have the parity of $|E|$, and in the odd-n cases $1+H\equiv2\bmod n$. Since $n+1\le n\varphi(n)$ there, (12) gives exactly j, as does (17) in the binary case. Taking $c_n$ small enough and m large, §1 supplies the required signs satisfying (7) or $R\ge H$ respectively. The functions all agree at the identity, so §§2–3 apply simultaneously. If two resulting varieties were geometrically isogenous they would be isogenous over a finite extension of degree divisible by n, by enlarging a field of definition. Their $J_t$ there would agree, since an isogeny is invertible up to rational scalar and identifies the cohomology and operations in the definition. This contradicts (1) for different indices. The theorem follows.

## 8. Explicit prime row counts

For an odd prime m start with the quadratic character modulo m on the nonzero indices. Its polynomial vanishes at 1 and has modulus $\sqrt m$ at every other m-th root. Indeed in the squared absolute value substitute $u=av$ in the double sum over nonzero residues u,v. The inner additive sum over v is $m-1$ for $a=1$ and $-1$ otherwise, giving m after multiplication by the character of a and summation.

Delete the nonzero indices outside E, one index in the binary case or three in the odd case. Denote this number by b. The remaining coefficient sum $H_0$ has absolute value at most b. Reverse $|H-H_0|/2$ signs of the needed type to achieve (18), for instance using the smallest possible indices. This is possible whenever $H\le|E|$ with the required parity. It gives

```math
R\ge\sqrt m-H-2b .                              \tag{19}
```

Thus for $n=2$ one can take every $j\le\lfloor(\sqrt m+4)/8\rfloor$ for large prime m. For fixed odd n and large prime m coprime to n it suffices to take $H=n\varphi(n)(j-1)+1$ with $(1+\sqrt n)H+6\le\sqrt m$ and $\sqrt m-H-6>4$. For $m=65537$ these give respectively $j=1,\ldots,32$ for $n=2$, and $j=1,\ldots,16$ for $n=3$. The corresponding dimensions are $8m$ and $18m$.

The following checks use integer arithmetic. The first loop constructs every indicated sign choice and checks (19) by its squared inequalities, without approximating a minimum modulus. The second tests the margin construction, including the composite case where some active differences are not units. It builds aggregate entries and checks the capacities and exact margins. These are tests of the finite arrays; the common arithmetic fields are supplied by §§2–3.

```js
const test = ok => { if (!ok) throw Error("failed check") };
const m = 65537;
for (let i=2; i*i<=m; i++) test(m%i!==0);
const chi = Array(m).fill(-1);
for (let i=1; i<m; i++) chi[i*i%m] = 1;
test(256**2<=m);
for (const [n,count] of [[2,32],[3,16]]) {
  const b = n===2 ? 1 : 3;
  let H;
  for (let j=1; j<=count; j++) {
    H = n===2 ? 4*j-3 : 6*(j-1)+1;
    const s = n===2 ? chi.slice(1,m-1) : chi.slice(4);
    const sum = () => s.reduce((x,y)=>x+y,0);
    const before = sum(), direction = Math.sign(H-before);
    let left = Math.abs(H-before)/2;
    test(Number.isInteger(left) && Math.abs(before)<=b);
    for (let e=0; e<s.length && left; e++)
      if (s[e]===-direction) { s[e]*=-1; left-- }
    test(left===0 && sum()===H);
    const R0 = 256-H-2*b;
    test(n===2 ? R0>=H : R0>4 && R0**2>=3*H**2);
  }
  console.log(n, (n===2 ? 8 : 18)*m, count, H);
}
// 2 524296 32 125
// 3 1179666 16 91

const gcd = (a,b) => b ? gcd(b,a%b) : a;
function check(n,r,H) {
  const A = Array.from({length:n},(_,i)=>i);
  const unit = a => gcd(Math.abs(a),n)===1;
  const N = A.filter(unit).sort((x,y)=>(y===r)-(x===r));
  const M = Math.ceil(H/(n*N.length));
  const row = A.map(()=>0), col = A.map(()=>0), slot = A.map(()=>0);
  const used = new Set();
  function edge(i,v,a) {
    const key = i*n+v;
    test(unit(v-i) && !used.has(key) && Math.abs(a)<=n*M);
    used.add(key);
    let total = 0;
    for (const h of A) {
      const x = Math.sign(a)*Math.floor((Math.abs(a)+h)/n);
      test(Math.abs(x)<=M);
      total+=x; slot[h]+=x;
    }
    test(total===a);
    row[i]+=a; col[v]+=a;
  }
  function balance(v,w,a) {
    const i = A.find(i=>unit(v-i) && unit(w-i));
    test(i!==undefined && i!==0 && i!==r);
    edge(i,v,-a); edge(i,w,a);
  }
  let left=H;
  for (const v of N) {
    const a=Math.min(left,n*M); left-=a;
    edge(0,v,a);
    if (unit(v-r)) edge(r,v,-a);
    else {
      const w=(r-v+n)%n;
      edge(r,w,-a); balance(v,w,a-(v===r));
    }
  }
  if (!unit(r)) balance(0,r,1);
  test(left===0);
  for (const i of A) {
    const d=(i===0)-(i===r);
    test(row[i]===H*d && col[i]===-d && slot[i]===0);
  }
}
let checks=0;
for (const n of [3,5,9,15,21,25,45,105]) {
  const C = n*Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1).length;
  for (let r=1;r<n;r++) if (n%r===0)
    for (const H of [1,C,C+1,2*C-1]) {check(n,r,H); checks++}
}
console.log(checks);
// 96
```
