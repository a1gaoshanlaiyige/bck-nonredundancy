# Exterior divisors, weighted Abel lattices and the first finite K₂ kernel

> **导读**　设 $p\ge5$。在二维正则局部环 $\mathbf Z_p[[x,y]]/(p+P)$ 中，若 $P$ 是 $p+1$ 次齐次式且模 $p$ 没有重根，到分式域的 $K_2/p$ 映射的核只有两种可能的维数。把 $x^{p+1}+y^{p+1}$ 改成 $x^{p+1}+x^2y^{p-1}+y^{p+1}$，维数就少一；$p=5$ 时从 6 降到 5。
>
> §§1–5 先解决更一般的几何问题：把所有外部除子给出的关系写成雅可比簇中一组精确的赋值条件。§6 说明它为什么能算 $K_2/p$，§7 给出两种维数的分界。本文为未经同行评议的研究稿，不声称整系数 Gersten 猜想有反例。

**Abstract.** For the generic open of a completed homogeneous plane model of degree prime to the residue characteristic we describe the primary Picard group over every finite extension of constants. The exterior relations form a weighted Abel lattice. To compute it even in weights divisible by the residue characteristic, we vary effective divisors in elementary symmetric coordinates, not single points. A weight-two comparison turns this calculation into a criterion for the first finite kernel in degree two. For degree $p+1$ the criterion is membership in a four-dimensional space of binary forms.

## 1. Statement and a counting formula

Let $K/\mathbf Q_p$ be finite with uniformizer $\pi$ and residue field $k$. Let $P\in\mathcal O_K[x,y]$ be homogeneous of degree $N\ge3$, with $p\nmid N$ and simple geometric roots modulo the uniformizer. Set

```math
A=\mathcal O_K[[x,y]]/(\pi-P(x,y)),\qquad
 X=\operatorname{Spec}A[1/p],\qquad
 J=\operatorname{Pic}^0(\mathcal C),\quad
 \mathcal C:\ z^N=P(x,y)\ \subset\mathbf P^2_{\mathcal O_K}.
```

The last curve is smooth over $\mathcal O_K$. Its deck action on $J$ means **pullback** by $a_c:z\mapsto cz$. Fix $\tau^N=\pi$. For any finite extension $L/K$ inside a common algebraic closure write

```math
B=L(\mu_N,\tau),\quad G=\operatorname{Gal}(B/L),\quad
 e=e(L/K),\quad g_j=N-1-j\quad (1\le j\le N-2).
```

We put $X_L=X\times_K L$, $k_L,k_B$ for the residue fields, and $\mathcal P_L=\operatorname{Pic}(X_L)\{p\}$.

On tests over $B$ and on the corresponding residue rings use the twisted action

```math
g\star x=a_{g(\tau)/\tau}^*\,g(x),\qquad g\in G.
 \tag{1}
```

It gives the descent of the original Jacobian of $P(X,Y)=\pi Z^N$, since $z=\tau Z$ and pullback moves points by the inverse deck transformation. On the formal group $\widehat J$ take integral parameters $\xi_j$, in blocks of sizes $g_j$, in which $a_c^*$ acts by $c^{-j}$. Such parameters exist over $\mathcal O_K$ itself: the coaction of the diagonalizable group scheme $\mu_N$ is a grading modulo $N$, so lift a homogeneous basis of the cotangent space homogeneously. The indicated multiplicities follow from $H^1(\mathcal C,\mathcal O)$, using the monomials $x^{-i}y^{-b}z^{-j}$, $i,b,j\ge1,\ i+b+j=N$.

Define the Artin $k$-algebra and a subgroup

```math
R_B=\mathcal O_B/(\tau^{N-2}),\qquad
 \Xi_B=\{x\in\widehat J_k(\mathfrak m_{R_B}):\
             \xi_j(x)\in(\tau^j R_B)^{g_j}\text{ for every }j\}.
 \tag{2}
```

In these formulas $\mathcal O_K\to R_B$ factors through $k$, so the curve and formal law used on the right are entirely over the special field. A change of homogeneous parameters in block $j$ uses only monomials of positive weight congruent to $j\bmod N$, hence of weight at least $j$. This proves independence of coordinates and, by applying it to the group operations, that $\Xi_B$ is a subgroup.

**Theorem A.** There is an isomorphism

```math
\boxed{\quad
 \mathcal P_L\simeq
       \big(J_k(k_B)\{p\}\big)^{G,\star}
       \ \oplus\
       \left(\widehat J_k(\mathfrak m_{R_B})/\Xi_B\right)^{G,\star}.
       \quad}
 \tag{3}
```

It is compatible with restriction to larger constant fields, the constant-field conjugations, and norm. Restriction is injective. Norm is computed by the sum of conjugate images in a common normal extension, followed by inverse restriction on its image.

The order of the second summand is exactly

```math
\boxed{\qquad
  |k_L|^{\,\sum_{j=1}^{N-2}(N-1-j)(\lceil ej/N\rceil-1)} .
  \qquad}
 \tag{4}
```

In particular, its length does not depend on the special curve or its $p$-rank. Neither $\mu_N\subset K$ nor a prime-to-$p$ splitting degree for the markings is assumed. There is no congruence condition on $N$ relative to $p-1$, and $K$ may be arbitrarily ramified. The next four sections prove the formula, including its compatibility with maps. Sections 6 and 7 give the application to the first finite K-theory kernel.

## 2. The horizontal quotient

We record the geometry to clarify both surjectivity and all the relations in (3). The original projective model is

```math
\mathcal Y:\ P(X,Y)=\pi Z^N\quad\text{over }\mathcal O_L,\qquad
      y=[0:0:1]\text{ on its special fiber}.
```

Its special fiber is the reduced union of the lines through $y$ indexed by the geometric roots of $\bar P$. It is regular off $y$ by the Jacobian criterion on the fibers and flatness, and normal by the hypersurface criterion. Its completed local ring at $y$ is $A\otimes_{\mathcal O_K}\mathcal O_L$. This normal local ring is a domain. Each irreducible component over $k_L$ remains a single vertical prime there: the simple linear factors split after unramified extension into the same transitive orbits in the completed ring. The generic curve $Y$ is smooth and geometrically integral. The marks $Z=0$ form a finite étale divisor of degree $N$.

The restriction of divisors induces a quotient after localizing coefficients at $p$:

```math
\operatorname{Jac}(Y)(L)_{(p)}
        \longrightarrow \operatorname{Pic}(X_L)_{(p)}
        \longrightarrow0 .
 \tag{5}
```

Indeed every horizontal prime of the completed punctured model is the same closed generic point of $Y$ through $y$, with its degree unchanged. One way to see this is to take the closed horizontal quotient: it is a complete one-dimensional local domain finite over $\mathcal O_L$ (modulo the uniformizer its length is finite). Its coordinates lie in the maximal ideal of the ring of integers of a finite extension. Conversely, the closure of a closed point through $y$ is finite local over $\mathcal O_L$ by properness, quasifiniteness and henselianity; completion does not change this closure. A horizontal divisor can be made of degree zero by the marks after inverting $N$. Any obstruction to representing an $L$-point of the Jacobian by a rational divisor is killed by $N$: it disappears over every residue field of a mark, and one sums the corestrictions weighted by the degrees through the restriction–corestriction identity.

The kernel is generated after the same localization by degree-zero divisors whose closures are disjoint from $y$. For the converse direction, if the completed horizontal class is trivial, its closure differs by vertical divisors from a Cartier divisor after completion at $y$; every such vertical prime is the completion of a global component. Being Cartier descends there, since the associated rank-one reflexive module commutes with flat completion by finite presentations and double duals, and freeness descends. Away from $y$ the model is regular. A rational section generating the resulting line bundle near $y$ has divisor disjoint from $y$. Localization at $p$ merely clears denominators in this argument.

Exterior points, meaning those disjoint from $y$, specialize on the good curve to their own marks. In a suitable mark chart with $t=z/X$ or $z/Y$ they satisfy $t=\tau b,\ b$ integral. After extending constants, subtract from each such point its own mark. The remaining degree-zero combinations of marks are killed by $N$, by ratios of the linear forms on the base line. This also kills the corresponding rational Jacobian classes before extension by injectivity on field points. Thus it suffices to determine the subgroup of sums of these Abel differences for exterior zero-cycles rational over $L$.

## 3. Exactness of the weighted lattice

Normalize $v(\pi)=1$. In integral formal coordinates over $\mathcal O_B$ put

```math
H_\tau=\{x:\ \xi_j(x)\in \tau^j\mathcal O_B^{g_j}\}.
```

The twisted fixed elements are exactly the vectors with $\xi_j=\tau^j b_j,\ b_j\in\mathcal O_L^{g_j}$, since (1) acts by $g(\tau)^{-j}\tau^j$ on the conjugated coordinates. We show that the exterior subgroup of §2 in these coordinates is **all** of $H_\tau^{G,\star}$.

At a mark $P_\alpha$, over its unramified defining integers, let $A_\alpha(t)$ be the Abel difference of the point with parameter $t$ from the mark. There is a unique such formal section by the simple-root condition and Hensel lifting. The coordinates of its $j$-block have only powers $t^r$ with $r\equiv j\bmod N$: the section transforms by the inverse deck translate under pullback. This gives the required upper bound for every exterior point, and hence for sums, even over extensions.

For the reverse bound one must not assume that $j$ or $j!$ is a unit. At a mark use a whole effective divisor of degree $N-2$, with points $t_i=\tau b_i$. The $b_i$ need not be individual rational points; they are the roots of a monic polynomial with integral coefficients. Equivalently choose their elementary symmetric coordinates $s_1,\ldots,s_{N-2}$ freely in the defining ring of the mark over $\mathcal O_L$. Every root is integral. In the **original** model the transverse parameter is $b_i=Z/X$ or $Z/Y$, and the other coordinate is the unique Hensel lift through $\alpha$ of the equation with right side $\pi b_i^N$. Thus the divisor minus the same number of copies of the mark is defined over the mark field in the original model, including repeated roots. Sum its conjugates over $L$. This gives actual rational relations, not only relations after splitting the markings.

The sum of the $A_\alpha(t_i)$ is integral and symmetric in the $t_i$, hence a formal power series over the defining integers in their elementary symmetric coordinates $e_r(t)$, with the latter of weight $r$. Block $j$ only has monomials of weight congruent to $j\bmod N$. Substitution $e_r(t)=\tau^r s_r$ and division of block $j$ by $\tau^j$ therefore gives convergent restricted series integral over the original mark field, since every remaining weight excess is a nonnegative multiple of $N$. Modulo the maximal ideal the result depends only on $s_1,\ldots,s_j$, and is affine linear in $s_j$. Taking formal sums across marks preserves the same triangular assertion.

Here is the diagonal coefficient, including its exact scalar. Let $\omega_j$ be a vector of invariant differentials dual at zero to the chosen $j$-coordinates. If

```math
A_\alpha^*\omega_j=(v_{j,\alpha}t^{j-1}+\cdots)\,dt ,
```

the coefficient of $s_j$ just described is

```math
(-1)^{j-1}v_{j,\alpha}.
 \tag{6}
```

It suffices to compute the linear coefficient of $e_j(t)$ over characteristic zero. Passing to formal logarithms with identity differential does not change that coefficient, since terms nonlinear in the output have no linear term in the elementary coordinates. The relevant log term is $(v_{j,\alpha}/j)\sum_i t_i^j$; Newton's identity gives the coefficient $(-1)^{j-1}j$ on $e_j(t)$. This proves (6) as an equality of integral coefficients, **before** reducing the characteristic. The proof allows arbitrarily large $j$ divisible by $p$.

The diagonal linear maps from the marked parameter spaces onto the $g_j$ output directions are surjective modulo the maximal ideal. To check rank, extend the residue field to its algebraic closure, and choose an affine coordinate $w$ with all marks finite. In that chart $t^N=\bar P(w,1)$; the pertinent basis of differentials by adjunction is

```math
w^i\,dw/t^{N-j},\qquad 0\le i\le N-2-j.
```

At a mark $\alpha$ the initial coefficients are $N\alpha^i/\bar P'(\alpha,1)$. This has full row rank by Vandermonde, unchanged by any invertible change of coordinate at a mark or of output basis. Before geometric base change, the domain is the product of the finite unramified mark algebras, and summing conjugates gives the trace-linear maps. After base change these are exactly the separate columns just used, even when a mark degree is divisible by $p$. Thus no averaging by such a degree is involved.

Now solve successively in the residue field, since every diagonal map is onto. The Jacobian of this restricted-series map at the resulting point has full row rank by the same triangular description. Lift to the given targets $b_j$ over $\mathcal O_L$ by successive linear correction, or Hensel's lemma with a full-size minor. The variables at each mark are the coefficients of the monic polynomial used above. This realizes every desired vector of $H_\tau^{G,\star}$ and proves the assertion.

This use of effective divisors rather than single marked points is essential to the proof. In positive characteristic the first derivative of the $j$-th power of a single parameter can vanish identically. The derivative in the $j$-th elementary symmetric coordinate need not vanish.

## 4. Finite descent and the order

Under the twisted identification of Jacobians, an auxiliary finite group whose $p$-primary part computes the desired quotient is now

```math
J(\mathcal O_B)^{G,\star}/H_\tau^{G,\star}.
```

The group $H_\tau$ contains the kernel of reduction modulo $\tau^{N-2}$, and its image in that reduction is exactly $\Xi_B$ by smooth formal coordinates. Reduction is onto by smoothness and completeness. Moreover

```math
H^1(G,H_\tau)=0
 \tag{7}
```

for the twisted action. To see this, filter by intersection with the formal depth filtration, using the normalized integer valuation on $B$. At positive depth each graded quotient is a sum of residue vector spaces for the blocks whose required depths have been reached. The group laws at this depth are additive, with the indicated semilinear action. Inertia has order prime to $p$, since adjoining $\mu_N$ is unramified and adjoining the root $\tau$ is tame. After inertia invariants, Galois acts semilinearly over the residue extension. By vector-space descent and the normal basis theorem each such additive group has vanishing first cohomology over the residue Galois group, including in unramified degrees divisible by $p$. This proves (7) by lifting a coboundary one depth at a time in the complete group. The same argument would apply to the full formal subgroup.

It follows that fixed points commute with passage to $J_k(R_B)/\Xi_B$. The finite local ring $R_B$ contains a canonical coefficient field $k_B$, using the unique roots lifting the elements of that finite perfect field in equicharacteristic. All the deck roots also reduce into this coefficient field. Hence

```math
J_k(R_B)=J_k(k_B)\oplus\widehat J_k(\mathfrak m_{R_B})
```

equivariantly for (1). Both quotients here are finite, so the $p$-local quotient in (5) is the primary part and gives (3). In particular finiteness is obtained inside the calculation.

To count the formal part one can use fixed coordinates **before** the finite reduction, by (7). Its numerator has parameters

```math
\xi_j=\tau^j b_j,\qquad
                 b_j\in L^{g_j},\qquad v(b_j)>-j/N ,
```

and the denominator requires $b_j\in\mathcal O_L^{g_j}$. The quotient need not use coordinatewise addition or even coordinatewise reduction. For the index filter both groups by the common depth of the $\xi$-coordinates. At a positive depth $\delta$ the group law is addition in the first terms. The numerator has one $k_L$ per coordinate for which $\delta=j/N+t/e$ for some integer $t$; the denominator requires in addition $t\ge0$. These terms are independent because the fixed coordinates are freely parametrized by the $b_j$'s. Above the largest threshold the two groups coincide. The number of intervening negative values of $t$ is exactly $\lceil ej/N\rceil-1$ for each coordinate. Multiplying the graded indices proves (4).

## 5. Maps and the finite data they need

All models use the same $\tau$. On passing to $L'\supset L$ the composite with $B$ is $B'=L'(\mu_N,\tau)$, and the Artin ring maps $R_B\hookrightarrow R_{B'}$ are injective by valuations. The coordinate bounds in $\Xi_{B'}$ intersect the smaller ring in exactly the original bounds. Thus restrictions in (3) are injective. Formula (1) also describes conjugation between constant fields, using the chosen $\tau$ to compare the charts. For norms take a common normal extension of the target field: the pullback of a norm is the sum of the conjugate pullbacks by base change of the finite étale generic maps. These pullbacks agree with the geometric identifications of §2, so injectivity recovers the norm uniquely. This proves the asserted diagram statement, without assuming all these norms are onto.

A useful precision bound follows. Write

```math
h_B=e(B/K)=\operatorname{lcm}(e,N),\qquad
      b_B=(N-2)h_B/N,\quad a_B=\lceil\log_p b_B\rceil .
 \tag{8}
```

The first equality holds because $\mu_N$ is unramified and the value of $\pi^{1/N}$ adds the indicated denominator; after unramified extension the prime-to-$p$ roots of units cause no further ramification. The second quantity is the nilpotence length of the maximal ideal in the ring in (2), with length one for the field. Multiplication by $p^a$ on the special formal group factors through relative Frobenius to the $a$-th power. Thus **only** its connected $p^{a_B}$-kernel is needed in the formal term. At $a_B=0$ that term is zero. A morphism of such truncated connected groups commuting with $\mu_N$ preserves the weighted cutoffs: lift the coordinate images homogeneously to formal power series, which is possible by the weight decomposition even for a quotient algebra, and use the weight argument of §1. The étale special term is finite and uses only rational torsion over $k_B$. For example a height with $p^a>(1+\sqrt{|k_B|})^{2\dim J}$ suffices there by the Weil bound, though often very wasteful.

In particular, an equivariant isomorphism of the special $p$-divisible groups over $k$ induces an isomorphism of the entire restriction–norm diagrams, without requiring an isomorphism of the polarized special Jacobians. For any finite collection of constant fields one can instead use a single sufficiently large finite truncation, including the finitely many normal closures used to compute the norm maps. Formula (3) is also a direct if potentially expensive finite algorithm: use the finite group scheme on $R_B$, form the indicated subgroup and quotient, take twisted fixed points, and apply the finite field maps. This uses no characteristic-zero period calculation.

## 6. The ordinary quotient of the second K-group

In this section take $L=K(\mu_p)$, $\Delta=\operatorname{Gal}(L/K)$, $F=\operatorname{Frac}A$, and write $\omega$ for the mod-$p$ cyclotomic character, or its Teichmüller lift when acting on a primary group. We shall use

```math
\boxed{\quad
   \ker\{K_2(A)/p\longrightarrow K_2(F)/p\}
       \ \simeq\ \big(\mathcal P_L/p\otimes_{\mathbf F_p}\mu_p(L)\big)^\Delta .
 \quad} \tag{9}
```

Thus after choosing a root this is the $\omega^{-1}$-eigenspace of the primary Picard quotient. We give the proof, since neither surjectivity of the full mixed-characteristic étale comparison in weight two nor a general Gersten conjecture is needed.

**The motivic edge.** The ring $A$ is regular local of dimension two: the defining equation has nonzero linear part in the uniformizer, and $x,y$ generate the maximal ideal of the quotient. It is complete, excellent, and flat over $\mathbf Z$. The affine open $X$ is regular of dimension one. Its étale $p$-cohomological dimension is at most three by [Gabber–Orgogozo, Theorem 6.1](https://arxiv.org/pdf/0706.0671#page=15), since $k$ is a finite field of characteristic $p$.

For $Y=\operatorname{Spec} A,X,\operatorname{Spec} F$, let $M_j(Y)$ denote motivic cohomology in weight $j$ with derived $\mathbf Z/p$ coefficients. The natural motivic filtration of $K(Y;\mathbf Z/p)$ starts in weight zero, has layers $M_j(Y)[2j]$, and has increasingly connective tails; see [Bouis, Theorem 4.46, Proposition 4.49, Corollary 4.55](https://arxiv.org/pdf/2412.06635#page=45). These assertions pass to the cofiber of multiplication by $p$.

For positive $j$, the groups $H^q M_j(A)$ vanish for $q>j$: on integral coefficients use [Bouis, Corollary 2.10, Proposition 2.14 and Theorem 3.27](https://arxiv.org/pdf/2507.16501#page=7), respectively in degrees $j+1,j+2$ and higher, then take the coefficient triangle. The same bound holds on the field and on all the local rings of $X$, where the dimension is at most one and the henselian assertion is unnecessary. By [Bouis, Corollaries 5.6 and 5.12–5.13](https://arxiv.org/pdf/2412.06635#page=58) comparison on $X,F$ with étale coefficients $\mu_p^{\otimes j}$ is an isomorphism through degree $j$, and

```math
H^j M_j(A)\hookrightarrow H^j M_j(X)
```

is injective, with an isomorphism below $j$. The comparisons also give vanishing in negative degrees in weight zero.

We need $H^4 M_3(X)=0$. For positive $j$, the local bound and the comparison through degree $j$ just used identify the Zariski motivic complex on $X$ with the truncation through degree $j$ of $R\epsilon_*\mu_p^{\otimes j}$, where $\epsilon$ is the change from étale to Zariski sites. Indeed this can be checked at each Zariski stalk by finitarity of the motivic complexes ([Bouis, Corollary 4.59](https://arxiv.org/pdf/2412.06635#page=48)) and continuity of étale cohomology. Therefore $H^{j+1}M_j(X)$ injects into the corresponding étale group: the remaining sheaf complex starts in degree $j+1$. At $j=3$ that group vanishes by the cohomological dimension bound. The remaining global groups above $j+1$ vanish by dimension one.

Consequently weight two in total K-degree two gives an injection

```math
H^2 M_2(Y)\ \hookrightarrow\ K_2(Y;\mathbf Z/p)
```

with quotient a subgroup of $H^0 M_1(Y)$. Indeed layers of weights $j\ge3$ have no $\pi_1,\pi_2$ by the bounds above; layer one has zero $\pi_3$, and layer zero has zero $\pi_2,\pi_3$. We need no assertion that every weight-one edge class survives. These injections are natural, and the weight-one groups inject into the generic one because they are the corresponding groups of roots of unity on the integral open or on the field. This proves injectivity from $A$ to $X$ in K-degree two with coefficients, and identifies the kernel from $X$ to $F$ with

```math
\ker\!\left\{H^2_{\mathrm{\acute et}}(X,\mu_p^{\otimes2})
              \longrightarrow H^2_{\mathrm{\acute et}}(F,\mu_p^{\otimes2})\right\}.
```

**Lifting the kernel from the open.** Every member of the latter K-theory kernel is a finite sum of pushforwards from $K_2(\kappa(v);\mathbf Z/p)$, $v$ closed in $X$, by localization and dévissage on a regular curve; see [Quillen's theorems in Weibel, V §§4–6](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=33). By §2 the residue field $\kappa(v)$ is a finite extension of $K$, and its valuation ring $\mathcal O_v$ is finite over $A$ via the closed horizontal quotient. Each class lifts to $K_2(\mathcal O_v;\mathbf Z/p)$ by localization: $K_1(k_v;\mathbf Z/p)=0$ for the finite residue field $k_v$ of characteristic $p$, since $k_v^\times$ has order prime to $p$ and $K_0(k_v)$ has no torsion. Push the lift to $A$ using coherent K-theory, which agrees with K-theory on these regular schemes. Restriction to $X$ is exactly the original pushforward, by flat base change for the open immersion. Thus every generically zero class on the open comes from $A$. Finally $K_1(A)=A^\times$ injects into $K_1(F)$, so the coefficient exact sequences identify the kernel for $A\to F$ with that on ordinary quotients $K_2/p$.

**Kummer calculation.** The extension $X_L/X$ is finite étale with group of order prime to $p$; its generic fiber is integral by §2. Hochschild–Serre therefore computes the étale kernel above by taking invariants after extension of constants. On $X_L$ one factor of $\mu_p^{\otimes2}$ is constant. The kernel with the remaining twist is $\operatorname{Pic}(X_L)/p$, by Kummer and injectivity of the cohomological Brauer group of a regular curve into that of its field. For the last injectivity one can use the étale divisor sequence for the generic inclusion $\iota$: the quotient of $\iota_*\mathbf G_m$ by $\mathbf G_m$ is the sum of the closed-point copies of $\mathbf Z$, with zero $H^1$, while $R^1\iota_*\mathbf G_m=0$ by Hilbert 90. Section 4 gives finiteness after localization at $p$, so the quotient is $\mathcal P_L/p$. This proves (9).

## 7. A classification at the first degree-two level

Here is a concrete consequence outside the range $N\mid p-1$. Suppose $p\ge5$, $K/\mathbf Q_p$ unramified of degree $f$, $\pi=-p$, and

```math
N=p+1.
```

Write $P_0=\bar P$ for the reduced binary form and $g=p(p-1)/2$ for the geometric genus. Let $\delta(P_0)=0$ if

```math
P_0=a x^{p+1}+b x^p y+c x y^p+d y^{p+1}
 \tag{10}
```

and $\delta(P_0)=1$ otherwise. This condition is coordinate-independent: it is membership in the span of products of a $p$-th power of a linear form with a linear form.

**Theorem B.** The ordinary quotient kernel satisfies

```math
\boxed{\quad
 \dim_{\mathbf F_p}\ker\{K_2(A)/p\longrightarrow K_2(\operatorname{Frac}A)/p\}
        =f\left(\frac{(p-1)(p-2)}2-\delta(P_0)\right).
 \quad}
 \tag{11}
```

Thus even at the same tangent multiplicity with all geometric tangent directions distinct, the first finite kernel distinguishes the four-term locus.

**Proof.** Formula (9) asks for the $\omega^{-1}$-component of $\mathcal P_L/p$ with $L=K(\mu_p)$; this extension is totally ramified of degree $p-1$. There is no contribution of this character to special points. Indeed the inertia twisting over $L$ contains $\mu_{N/2}$ by $\gcd(N,p-1)=2$. On its invariants the action of $\operatorname{Gal}(L/K)$ factors through a group of order at most two: choose lifts in inertia over $K$, which act only by the deck transformations on special points, modulo that subgroup. The desired character has order $p-1>2$.

Write $\lambda=\zeta_p-1$. In the fixed coordinates of §4, the term at depth

```math
j/N-r/(p-1)>0,\qquad r\in\mathbf Z_{>0},
```

comes from $b_j$ of initial order $\lambda^{-r}$, and has tame character $\omega^{-r}$. In fact the twist in (1) cancels the action on $\tau^j$. The allowed $r$'s are less than $p-1$. Thus after taking the exact $\omega^{-1}$ projection **before** dividing by $p$, the only depths are

```math
\delta_j=j/(p+1)-1/(p-1),\qquad
           2\le j\le p-1,\qquad\text{with multiplicities }g_j=p-j .
 \tag{12}
```

The length before division by $p$ is $f\sum_{j=2}^{p-1}(p-j)=f(p-1)(p-2)/2$.

The positive minimum and maximum in (12) satisfy

```math
p\delta_2=\delta_{p-1}.
```

By (3), multiplication by $p$ can be taken **on the special formal group**, so it increases every positive depth by at least a factor $p$. Concretely a class supported in depth at least $\delta$ has such a representative, and one applies the $p$-series and then projects. Thus only the initial-to-final graded map can contribute. That map is the $p$-semilinear Hasse–Witt map

```math
H^1(\mathcal C_k,\mathcal O)_{2}
                \longrightarrow H^1(\mathcal C_k,\mathcal O)_{p-1}
 \tag{13}
```

up to the nonzero residue of $\pi/\lambda^{p-1}$. Indeed the leading $p$-series is the differential of Verschiebung after relative Frobenius, which on the Picard formal group gives the Frobenius action on $H^1(\mathcal O)$. For instance, raising the transition functions $1+u f_{ij}+O(u^2)$ of a deformation of the trivial bundle to the $p$-th power gives the coefficient $f_{ij}^p$ at $u^p$. The scaling factor is $(\tau^2/\lambda)^p/(\tau^{p-1}/\lambda)=\pi/\lambda^{p-1}$. All higher terms have greater depth. The target is a single $k$-line.

For clarity the induced map on the associated graded can be read in a common finite extension where the formal group is good. The projected class can be represented with all coordinates at least at its filtration depth, since the filtration is the image of the group at that depth and all the necessary projections are exact. Terms already in the exterior subgroup map back to it. At the two depths in question each contributing block in (12) is unique; the target coefficient lies below its own cutoff. Thus no identification of the full group with a direct sum of its graded pieces has been used.

It remains to decide exactly when (13) vanishes. Over an algebraic closure choose an affine coordinate $w$ with all roots finite and write $P_0(w)=P_0(w,1)$. By Serre duality, Frobenius and Cartier are semilinear adjoints (see [Achter–Howe, §§2.2–2.4](https://arxiv.org/pdf/1710.10726#page=5)). The dual Cartier test is the image of the single differential $dw/t^2$, $t^{p+1}=P_0(w)$; this is the target-dual differential of (6). Its Cartier image lies in the source-dual sector because $2p\equiv p-1\bmod(p+1)$. Equivalently,

```math
\frac{dw}{t^2}=(t^2)^p\,\frac{dw}{P_0(w)^2}.
```

By $p^{-1}$-linearity and compatibility with the separable map to the line, it vanishes under Cartier exactly when $dw/P_0(w)^2$ does. The latter has only double poles at the simple roots. At a root $\alpha$ the coefficient of the simple-pole part is

```math
-P_0''(\alpha)/P_0'(\alpha)^3.
```

A nonzero residue gives nonzero Cartier image; if all residues are zero, partial fractions make the differential exact. Thus the map vanishes precisely when $P_0''=0$, since its degree is less than the number of roots. In degree $p+1$ this is exactly (10). Otherwise the rank is one over $k$, i.e. $f$ over $\mathbf F_p$. Subtract this image length from the preceding length to prove (11).

For each $p\ge5$, two explicit examples over $\mathbf Z_p$ are

```math
P=x^{p+1}+y^{p+1},\qquad
             P'=x^{p+1}+x^2y^{p-1}+y^{p+1}.
```

The second is squarefree on reduction: a multiple affine root would satisfy $w^{p-1}=-2$ and $w^2=1$, impossible for $p\ne3$. Infinity is not a root of either form. Their dimensions are respectively $(p-1)(p-2)/2$ and one less. For $p=5$ these are 6 and 5, and for $p=7$ they are 15 and 14. This computation concerns the quotient by $p$. A nonzero kernel there does not imply that $K_2(A)\to K_2(F)$ has a nonzero integral kernel. The homogeneous equation in §1 is part of the hypotheses; no replacement of a general equation by its initial form is used.
