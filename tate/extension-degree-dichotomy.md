# Which extension degrees can amplify Tate source powers?
## A split-prime criterion for abelian splitting fields and its failure for metabelian fields

> **导读**　固定特征 p 与扩域次数 t，阿贝尔分裂域中能否有平方根量级的放大，恰由 t 和 2(p−1) 是否互素决定。只把群放宽到导群交换，任何 t≥2 都能达到这一量级。证明要用单个分解群到底固定多少素点，而不是只看幂次。本文为研究稿，未经同行评议。

Let $X/\mathbf F_Q$ be an abelian variety of dimension g in characteristic p. Write $J_t$ for the least positive integer j such that the rational $\ell$-adic arithmetic Tate classes on the first j self-powers over $\mathbf F_{Q^t}$ generate those on all self-powers. The operations are linear combinations, cup products, and homomorphism pullbacks and pushforwards over this same field. Intermediate powers are unrestricted and $\ell\ne p$. By splitting field we mean the splitting field over the rationals of the original Frobenius polynomial.

**Theorem.** Fix p and an integer $t\ge2$. In exact dimension g, as $g\to\infty$, the largest possible amplification $J_t/J_1$ is of order $\sqrt g$. This remains true if the splitting field is required to be **metabelian**, i.e. to have abelian commutator subgroup.

If the splitting field is required to be **abelian**, the answer is

```math
\sup_X\,J_t/J_1=
 \begin{cases}
  \Theta_t(\sqrt g)&\gcd(t,2(p-1))>1,\\
  \Theta(1)&\gcd(t,2(p-1))=1 .
 \end{cases}                                                              \tag{1}
```

In the bounded case, $J_t\le\max(J_1,4)$ in every dimension. In all growing cases there are principally polarized examples with $J_1=1$. The constants for a fixed t need not depend on p. The fields of definition are finite extensions of $\mathbf F_p$ and may vary. In particular the unrestricted result holds also for $t=p$.

The [quadratic-extension theorem](quadratic-extension-amplification.md), abbreviated [Q], gives the universal upper bound $\lceil120\sqrt g\,J_1\rceil$ for $J_t$ and handles all even t by ordinary examples. This paper addresses odd degrees. The general construction uses rational Newton slopes; **no ordinarity assertion** is made for it. The results concern generation in invariant cohomology, not the algebraicity of Tate classes.

The difference in (1) has a concrete explanation. In the abelian case a decomposition group acts on each label by roots of unity, providing short relations for certain phases. In the metabelian case we arrange that the decomposition group fixes one point of an affine line, not every point. A first moment on that line detects a phase which cannot be removed by a short relation.

## 1. The obstruction for abelian splitting fields

Use [Q], §1. Choose an oriented root from each nonreal pair and include each real root. A signed count vector z has width $\max_i |z_i|/b_i$, where $b_i$ is the multiplicity of its label $\alpha_i$. Put

```math
\theta(z)=\prod_i(\alpha_i/\sqrt Q)^{z_i},\quad
  L^{(t)}=\{z\in\mathbf Z^n:\sum_i z_i\text{ even},\ \theta(z)^t=1\}.
```

The least positive integer bounding the widths of generators of $L^{(1)}$ is $J_1$. Generators of $L^{(t)}$ give an upper bound on $J_t$ because merging labels cannot increase width. In the absence of collisions the same criterion is exact for $J_t$.

Suppose K is the abelian splitting field, $t$ is odd, and $\gcd(t,p-1)=1$. Let B be the decomposition group at a prime above p. For each $b\in B$ and each root $\alpha$, the quotient $b\alpha/\alpha$ is a root of unity. Indeed b fixes **all** primes over p by commutativity. The quotient is a unit everywhere finite, and every archimedean modulus is one.

The finite phase image $\theta(L^{(t)})$ has order dividing t. For each prime power $l^a$ exactly dividing its order, take z whose phase has that order $l^a$. Here and below l is an odd prime distinct in role from the coefficient prime $\ell$, and may equal p. There is $b\in B$ acting nontrivially on $\mu_l$: otherwise $\mu_l\subset\mathbf Q_p$, impossible for odd l not dividing $p-1$, including $l=p$. Since the total count is even, the denominator is rational, and

```math
b\theta(z)/\theta(z)=\prod_i(b\alpha_i/\alpha_i)^{z_i}
```

also has order $l^a$. One quotient $\rho=b\alpha_i/\alpha_i$ thus has order d divisible by $l^a$.

Write $d/l^a\equiv u+v\bmod d$ with u and v units. This is possible by the Chinese remainder theorem: modulo odd primes avoid two residues for u, and modulo two the target is even whenever d is even. Two conjugates of $\rho$ with these exponents exist by surjectivity on the cyclotomic subfield. Their product has order precisely $l^a$. It is realized by the sum of two differences of labels, of even total count and width at most four, reversing signs at conjugate orientations when necessary. This vector belongs to $L^{(t)}$. Doing this for each prime divisor generates the entire phase image. The kernel is $L^{(1)}$, proving the bounded assertion. For the constant lower bound take powers of an ordinary elliptic curve, for instance one with trace one over $\mathbf F_p$.

## 2. A small lattice with a cyclotomic quotient

For the rest of the proof fix any odd prime l dividing t. We first produce a CM Galois field $K_0$ containing a primitive l-th root $\zeta$. Write

```math
\Gamma=\operatorname{Gal}(K_0/\mathbf Q),\quad c=\text{complex conjugation},
 \quad \Omega=\Gamma/B,\qquad \sigma\zeta=\zeta^{\chi(\sigma)} ,
```

where B is a chosen decomposition group over p. We need an integral lattice W of functions on $\Omega$, antisymmetric under c, generated by the $\Gamma$-orbit of one f, with a surjection

```math
\lambda:W\longrightarrow\mathbf F_l,\qquad
      \lambda(f)=1,\quad \lambda(\sigma w)=\chi(\sigma)\lambda(w).          \tag{2}
```

The action on functions is by inverse substitution. Set $W_0=\ker\lambda$. All the integral lattices and orbit lists used here have only finitely many possibilities for fixed l, independently of p.

**Abelian option, $p\equiv1\bmod l$.** Use $K_0=\mathbf Q(\zeta)$, $\Gamma=\Delta=\mathbf F_l^\times$, $B=1$. Let $f=\mathbf e_1-\mathbf e_{-1}$ in the integral permutation lattice on $\Delta$; the translates span the antisymmetric functions. Put $\lambda(\mathbf e_a-\mathbf e_{-a})=a$. This is well defined and gives (2).

**Metabelian option, any p.** Choose an imaginary quadratic field M split at p and disjoint from $\mathbf Q(\zeta)$, for example $\mathbf Q(\sqrt{-\eta})$ for an auxiliary prime $\eta\equiv-1\bmod8p$, $\eta\ne l$. Let $E=(M\mathbf Q(\zeta))^+$. Its Galois group identifies with $\Delta$ by using the lifts fixing M. We use a totally real normal extension $R/\mathbf Q$ containing E, with

```math
\operatorname{Gal}(R/\mathbf Q)=\operatorname{AGL}_1(\mathbf F_l)
          =\mathbf F_l\rtimes\Delta ,
```

where the translation subgroup fixes E, and every prime over p in E splits completely in R. The existence proof is in §3.

Take $K_0=RM$, with Galois group the direct product of this affine group and $\{\pm1\}$; M supplies the sign. The action on $\zeta$ is multiplication of the affine multiplier by this sign, since $EM=M\mathbf Q(\zeta)$. As p splits in M, B is in the affine factor. Its projection to $\Delta$ is injective by splitting over E. Thus it fixes a point on the affine line, by averaging any orbit in characteristic l. Choose this point as zero, so that the coset space $\Omega$ maps equivariantly to $\mathbf F_l\times\{\pm1\}$.

Use the augmentation lattice

```math
W=\{(w_i)_{i\in\mathbf F_l}\in\mathbf Z^l:\sum_i w_i=0\}
```

represented on the latter space by $(i,\epsilon)\mapsto\epsilon w_i$ and pulled back to $\Omega$. Take $f=\mathbf e_1-\mathbf e_0$; its orbit includes all ordered differences. The first moment

```math
\lambda(w)=\sum_i i w_i\bmod l
```

satisfies (2): translations do not affect it because the sum is zero. Here $W_0$ is even generated by translates of one second difference. Indeed modulo those translates the successive differences are all equal, and their sum is zero, giving a quotient of order at most l. The first moment makes it exactly l.

## 3. The affine extension with prescribed splitting

We justify the field used in the metabelian option, including the case $p=l$. Choose arbitrarily many distinct rational primes away from p and l, split completely in $E(\zeta)$, by Chebotarev. Take as modulus $\mathfrak m$ the product of all their primes in E. The [ray class sequence and existence theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) (Milne, V.1.7 and Theorem 0.5) give

```math
\mathcal O_E^\times\longrightarrow
      (\mathcal O_E/\mathfrak m)^\times\longrightarrow
      \mathrm{Cl}_{\mathfrak m}(E)\longrightarrow\mathrm{Cl}(E)\to0 .
```

Modulo l-th powers the local term contributes one regular $\mathbf F_l[\Delta]$-module for each rational prime: the factors are copies of the same prime field, permuted simply transitively. The loss in passing to the ray class group is bounded independently of their number. First quotient by the units, costing at most $\dim_{\mathbf F_l}(\mathcal O_E^\times/(\mathcal O_E^\times)^l)$; then tensor the resulting short exact sequence with $\mathbf F_l$, costing at most the l-rank of $\mathrm{Cl}(E)$ from the Tor term. Finally kill the classes of all primes over p, a further bounded, $\Delta$-stable quotient.

Since $l\nmid|\Delta|$, semisimplicity now gives a one-dimensional quotient on which $\Delta$ acts by its natural character $a\mapsto a$. Class field theory gives a cyclic degree-l extension R of E with all primes over p split. The defining kernel is $\Delta$-stable, so the extension is normal over the rationals; equivariance of Artin symbols gives precisely the stated conjugation action. It is totally real since its degree over the totally real field E is odd and the extension is Galois. The group splits: a lift of a generator of $\Delta$ has $(l-1)$-st power in the translation subgroup fixed by this generator, hence trivial. This gives the affine group. We have used splitting over E, not the generally false assertion that p splits in E.

## 4. The cyclic array of frequencies

Let $r=l^s,\ s\ge1$. Use the vector spaces

```math
H^*=\mathbf F_l\oplus\mathbf F_r,\qquad U^*=H^*\oplus\mathbf F_l,
 \qquad N=|H|=lr ,
```

and their duals H and U; h is the image in H of $x\in U$. List the elements $x_i$ of $\mathbf F_r$ as the successive powers $1,a,\ldots,a^{r-2}$ of a primitive element followed by zero. Define

```math
y_i=(1,x_i)\in H^*,\qquad
       \xi_0=(0,0,1)\in U^*,\qquad \xi_{i+1}=\xi_i+y_i,\quad 0\le i<r.
```

The sum of all $y_i$ is zero, so the indices are cyclic. The lines spanned by the $y_i$ are distinct. The $\xi_i$ also span distinct lines, all outside $H^*$. Indeed the last component is always one, and the partial geometric sums $(a^j-1)/(a-1)$, $0\le j\le r-1$, repeat only at $j=0,r-1$, distinguished by their first components. Thus $y_i,\xi_i$ are independent, and their sum is $\xi_{i+1}$.

Write $g_0(v)=l\mathbf1_{v=0}-1=\sum_{\nu\in\mathbf F_l^\times}\zeta^{\nu v}$. We use the following integral functions on $\Omega\times U$, odd under c. The group $\Gamma\times U$ acts by inverse substitution, translating the U coordinate.

* **Central orbit:** $f(\omega)\mathbf1_{h=0}$.
* **Vertex i:** $f(\omega)\big(g_0(y_i(x))+g_0(\xi_i(x))-g_0(\xi_{i+1}(x))\big)$.
* **Edge i:** $f_j(\omega)g_0(\xi_i(x))$, for one list of nonzero $f_j\in W_0$ whose $\Gamma$-orbits generate $W_0$, dropping any repeated orbit. One can simply start with an integral basis.

For every displayed function include its entire orbit and orient opposite pairs. Let $\mathcal F$ be representatives of the orbit of f modulo sign, and $\mathcal F_0$ representatives for the union of the chosen orbits in $W_0$, again modulo sign. The oriented functions are precisely:
* at every $h_0\in H$, one central translate for each member of $\mathcal F$;
* at each vertex, for each member of $\mathcal F$, all $l^2$ shifts $a,b$ of the first two arguments of $g_0$, with the third shifted by $a+b$;
* at each edge, for each member of $\mathcal F_0$, all l shifts of its argument.

To see that this enumeration has no hidden identifications, the central Fourier support contains the zero frequency, the vertex supports are distinct triples of lines without zero, and an edge support is a single punctured line. Within a support, a nontrivial change of one of the shifts multiplies the coefficients along that line by a nonconstant character on $\mathbf F_l^\times$ since l is odd. This cannot be accounted for by a common scalar change of the function on $\Omega$. The two independent shifts at each vertex are realized by U. In particular the total number of oriented slots is

```math
r\big((l+l^2)|\mathcal F|+l|\mathcal F_0|\big).          \tag{3}
```

Take one integer count for each slot. The **valuation lattice** consists of those counts for which the sum of these functions with the indicated counts vanishes. Sections 5–6 concern this literal lattice of functions, and §§7–8 realize it arithmetically.

## 5. The residue carried around the cycle

Write $\mathcal O=\mathbf Z[\zeta]$, $\varpi=1-\zeta$, and $W_{\mathcal O}=W\otimes\mathcal O$, with analogous notation for $W_0$. Aggregate the central counts at h into $Z(h)\in W$ using the list $\mathcal F$. At vertex i aggregate the counts for shift $a,b$ into $T_{i,a,b}\in W$ by the same list, and put

```math
T_i(X,Y)=\sum_{a,b=0}^{l-1}T_{i,a,b}X^aY^b,\qquad
  A_i=T_i(\zeta,1),\quad B_i=T_i(1,\zeta),\quad C_i=T_i(\zeta,\zeta).
```

On edge i aggregate the counts of shift b using $\mathcal F_0$ into $S_{i,b}\in W_0$, and put $D_i=\sum_b S_{i,b}\zeta^b$. Each $D_i$ ranges over all of $(W_0)_{\mathcal O}$. Comparing Fourier coefficients in the U coordinate gives exactly the equations

```math
\begin{split}
       B_i-C_{i-1}+D_i&=0,\\
       Z(h)&=-\sum_i\operatorname{Tr}_{\mathbf Q(\zeta)/\mathbf Q}
                       \big(A_i\zeta^{y_i(h)}\big).
 \end{split}                                                               \tag{4}
```

The trace acts coordinatewise. For the edge equation, the frequency $\xi_i$ gives the displayed equation and its nonzero multiples give its conjugates. The second equation imposes no extra divisibility: the right side lies in W, and $\mathcal F$ spans W integrally.

Extend $\lambda$ to a homomorphism $\bar\lambda:W_{\mathcal O}\to\mathbf F_l$ by reducing coefficients modulo $\varpi$. At a given vertex $A_i,B_i,C_i$ have the same reduction in $W_{\mathcal O}/\varpi W_{\mathcal O}=W/lW$. Equation (4) shows that

```math
\mu=\bar\lambda(A_i)=\bar\lambda(B_i)=\bar\lambda(C_i)
                                                                            \tag{5}
```

is independent of i. This residue can be nonzero: set $T_i=f$ everywhere, all edge counts zero, and lift the prescribed Z. Doubling this vector makes its total count even without killing its residue.

There is a lower bound on **every** integral vector with $\mu\ne0$. Give the functions on $\Omega$ their usual Euclidean norm. For each i, $A_i\ne0$, so some coordinate is a nonzero cyclotomic integer. The sum of its squared absolute values over the $l-1$ embeddings is at least $l-1$ by the product formula for its nonzero integral norm and AM–GM. Parseval, using the distinct frequency lines, gives

```math
\frac1N\sum_h |Z(h)|_2^2
               =\sum_i\sum_{\nu=1}^{l-1}|\sigma_\nu A_i|_2^2
               \ge r(l-1),\quad \sigma_\nu(\zeta)=\zeta^\nu .              \tag{6}
```

Since $Z(h)$ is a linear combination of the fixed list $\mathcal F$, some original central count has absolute value $\gg_l\sqrt r$.

## 6. Bounded generators of the zero-residue part

We prove that the kernel of (5) on the valuation lattice is generated by vectors with **all original counts** bounded by a constant depending only on l. We may impose even total count as well, at most doubling the constant: given generators, retain the even ones and use sums and differences of odd ones, including doubles. All lattices used locally below are subgroups or images of finitely generated free abelian groups in bounded dimension, with fixed matrices for fixed l. In particular the existence of finite generating sets in these local steps does not depend on s.

At a single vertex the exact image of $T\mapsto(B,C)$ is

```math
\{(B,C)\in W_{\mathcal O}^2:\ C-B\in\varpi W_{\mathcal O}\}.
```

Necessity follows by evaluation. For sufficiency take $T(X,Y)=P(Y)+(X-1)R(X)$, with $P(\zeta)=B$ and $R(\zeta)=(C-B)/(\zeta-1)$. Reduce exponents modulo l if needed and lift the coefficients in W to the list $\mathcal F$.

When $\mu=0$, at any vertex the common reduction of $B_i,C_i$ belongs to the image of $W_0$ in $W/lW$. Subtract a vertex move $B_i=C_i=w\in W_0$ with this reduction, adjusting the two incident edge terms $D_i,D_{i+1}$ by the required opposite amounts and filling in Z by (4). There are only finitely many choices of residue, so fix one lift for each. These moves reduce the problem to $B_i,C_i\in\varpi W_{\mathcal O}$ everywhere.

The constraints now separate **edge by edge**. At edge i the allowed pair $(B_i,C_{i-1})$ belongs to the fixed lattice

```math
\{(b,d)\in(\varpi W_{\mathcal O})^2:\ d-b\in(W_0)_{\mathcal O}\}.
```

Each of its generators lifts with the other component at each of the two vertices zero, because both entries are divisible by $\varpi$. Use $D_i=d-b$ and lift it on that edge. This step does not replace divisibility by $\varpi$ with divisibility by l. All other edges can be zero. Subtracting these moves leaves just the separate kernels of the vertex maps to $(B,C)$ and of the edge maps to D. Use generators for each of these fixed kernels in turn.

For each move above the central Z in (4) is forced by at most two affected vertices. Each individual $Z(h)$ therefore ranges over a fixed finite list for these moves: the character arguments take only l possible values. Lift each of these possible values once and for all to the central slots at h. After subtraction the remaining central counts lie in the fixed kernel of the map defined by $\mathcal F$ at each h, with generators supported at that h. This proves the bound. A move may affect many central rows, but the bound concerns the largest entry, not the total number of nonzero entries.

## 7. Weil numbers with the specified functions

Choose a totally real elementary abelian l-extension of the rationals with Galois group U, completely split at p and disjoint from $K_0$. For instance take the degree-l subfields of cyclotomic fields of distinct prime conductors split completely in $\mathbf Q(\zeta,p^{1/l})$, avoiding ramification of $K_0$. Such conductors exist by Chebotarev. The extension at each conductor is real since l is odd, and p is an l-th power residue there. Total ramification at the separate conductors gives independence. Alternatively the direct product with $K_0$ follows because $\Gamma$ has no quotient of order l: in the affine case the translation subgroup is the commutator subgroup.

The compositum K has group $\Gamma\times U$, complex conjugation c in the first factor, and the chosen decomposition group at p is B in the first factor. Thus the set of primes over p identifies with $\Omega\times U$. Fix one prime $\mathfrak p$, with restriction $\mathfrak q$ to $K^B$. This particular prime in $K^B$ has local field $\mathbf Q_p$: the completion upstairs over $\mathbf Q_p$ has group B and its fixed field is $\mathbf Q_p$. The prime has a single extension to K. In particular its norm is p, **even when p ramifies in K**. Choose $(\gamma)=\mathfrak q^k$ with $k>0$. The field $K^B$ has no real embeddings because c is central and does not lie in B. Consequently

```math
\mathrm N_{K^B/\mathbf Q}\gamma=p^k .
```

For $z=\sigma B\in\Omega\times U$ set $\gamma_z=\sigma\gamma$, independent of the representative. These elements have valuations at separate primes; at the corresponding prime the valuation normalized by $v(p)=1$ is k.

Choose an integer L larger than the absolute values of all entries of the functions in §4 and the uniform bound of §6 including its parity adjustment. All these choices can be made in terms of l alone. For each oriented function A set

```math
\pi(A)=\prod_{z\in\Omega\times U}\gamma_z^{L+A(z)},
                   \qquad Q=p^{2Lk}.
```

The number is integral, its product with its conjugate is Q, and its slopes are $(L+A(z))/(2L)$. Left translation of A realizes the Galois action and negating A realizes conjugation.

At exactly **one** vertex twist its entire orbit: replace $\pi(A)$ by

```math
\zeta^{\lambda(w)}\pi(A),
```

where $w\in\mathcal F$ is the function in the first variable of this oriented translate. Use the negative exponent at the opposite orientation. This is well defined by the uniqueness of the slot description, and Galois equivariant by (2). It does not change slopes. All distinct labels retain distinct slopes somewhere, even after positive powers, so there are no collisions and no real roots.

A signed relation has zero normalized valuations exactly when the sum of the indicated functions with its signed counts is zero, as in (4). For such a relation the untwisted normalized product is **identically one**: cancel the common $p^{Lk}$ per label by the norm identity and then the exponent of every $\gamma_z$ is zero. The remaining normalized product after extension of degree t is exactly $\zeta^{t\mu}$, since the value of the polynomial at the twisted vertex reduces modulo $\varpi$ to its count sum with coefficients in W. This establishes the required phase on the actual labels rather than only on a model of their valuations.

## 8. Multiplicities, polarization and exact dimensions

Take all the labels in §7 with equal multiplicity $2L$. This polynomial is realized over $\mathbf F_Q$ by the [Honda–Tate criterion, Remark 2.3](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5): the slopes have denominators dividing $2L$, hence multiplicity times local degree times slope is integral. The polynomial has no real roots and has the required reciprocal symmetry. Call the resulting abelian variety Y. By [Zarhin's quaternion trick](https://arxiv.org/pdf/2010.07995#page=2), $(Y\times Y^\vee)^4$ has a principal polarization over the same field. Its root multiplicities are $16L$, since Y and its dual are isogenous. This constant factor enters the width estimates on **both** sides.

The arithmetic lattice at degrees prime to l is the even part of the kernel in §6, so $J_1=1$ and in fact $J_u=1$ whenever $l\nmid u$. At every degree divisible by l all even vectors of the valuation lattice are allowed. A doubled vector from §5 has nonzero residue, so generators must include some vector of nonzero residue. By (6) its width is $\gg_l\sqrt r/(16L)$. Formula (3) gives dimension

```math
16Lr\big((l+l^2)|\mathcal F|+l|\mathcal F_0|\big)=C_l r .
```

For a fixed option this constant is independent of s; one can use uniform choices or upper bounds in terms of l alone.

To pad the dimension, include from the start an independent imaginary quadratic field split at p, available by the same choice of auxiliary primes. In the enlarged product Galois group inflate all the old functions, and use the prime and generator from the full enlarged construction. Complex conjugation now acts also on the added factor, so the inflated functions are still odd. For one additional orbit take the function L times the sign of that quadratic factor. The corresponding pair has slopes zero and one, gives an ordinary elliptic curve at multiplicity one, and is independent of all the earlier functions: subtract the two evaluations at the added coordinate. Hence its signed count must vanish, also after any extension. An arbitrary number of copies gives principal polarization in all larger dimensions without altering either threshold. Taking the largest $r=l^s$ allowed by the dimension thus proves the claimed square-root lower bound in all sufficiently large exact dimensions.

For odd t take any prime divisor l, using the abelian option if $l\mid p-1$ and otherwise the metabelian construction. For even t use [Q]. Subfields which are themselves splitting fields have Galois group a quotient of the constructed group, still abelian or metabelian as required. Together with §1 and the universal upper bound this proves (1) and the unrestricted theorem.
