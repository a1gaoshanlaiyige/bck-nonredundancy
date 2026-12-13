# The Newton polygon from one finite K-theory kernel

> **导读**　在 $\mathbf Q_p$ 的有限扩张上固定模型，考虑对应的光滑剩余曲线 $z^N=\bar P(x,y)$ 出发，$p\nmid N$。只看相关开曲线的一次常数扩张，在任一固定正偶数次 $K$ 群中取有限系数，再取到函数域映射的核。层数足够高时，仅凭这一个有限阿贝尔群的同构类型，就能读出原曲线的所有晶体斜率。需要知道群的初等因子，而非仅知道群阶。
>
> 方法分成两步。先把除子给出的赋值条件化成一组真正的 Witt 截断。再对同一个群的不同商取长度：庞大的主项被一个小模数消去，留下的阶梯函数记录斜率和重数。§1 给出结论，§10 是直接可用的反演规则。§11 举出两条四次曲线，它们的核在每层都同阶，但第二层分别有 9 个和 4 个阶为 169 的循环直和项。这里考察扩域后的泛开集，不把它当作原二维局部环上的核。本文是未经同行评议的研究稿。

**Abstract.** We compute the primary Picard groups of a family of mixed-characteristic generic opens using the finite Witt cohomology of a special curve. The construction works over arbitrary finite extensions of constants, including wild ones. We then invert the calculation. One sufficiently high cyclotomic layer, after adjoining an $N$-th root of the uniformizer, has a finite-coefficient K-theory kernel whose abstract elementary divisors determine the entire Newton polygon of the special curve. No transition maps, Frobenius labels or polarizations are required. The cutoff is explicit and independent of the residue degree.

## 1. One layer

Let $K/\mathbf Q_p$ be finite, with uniformizer $\pi$ and residue field $k$. Let $P\in\mathcal O_K[x,y]$ be homogeneous of degree $N\ge3$, prime to $p$, with simple geometric roots on reduction. Set

```math
A=\mathcal O_K[[x,y]]/(\pi-P(x,y)),\qquad
 X=\operatorname{Spec} A[1/p],\qquad
 C:\ z^N=\bar P(x,y)\ \subset\mathbf P^2_k .
```

The smooth projective curve $C$ has genus $g=(N-1)(N-2)/2$. Denote its Jacobian by $J$. Fix $\tau^N=\pi$. For $L/K$ finite put $X_L=X\times_K L$, and for $s\ge1$ abbreviate

```math
L_s=K(\tau,\mu_{p^s}),\qquad X_s=X_{L_s},\qquad F_s=\operatorname{Frac}(X_s).
```

Here and below the fraction field of an integral affine scheme means the field of fractions of its coordinate ring.

**Theorem A.** Fix any integer $u\ge1$. Put

```math
\begin{split}
 s_0&=2+v_p(e(K/\mathbf Q_p)),\qquad C_1=s_0+\lceil\log_p N\rceil+2,\\
 k_*&=1+\lfloor\log_p g\rfloor,\qquad
 s>8g^2(2g+C_1+k_*+4).
 \end{split}                                                      \tag{1}
```

For any such integer $s$, the ground data $K,\pi,\tau,N,s$ and the isomorphism class of the **single finite abelian group**

```math
\boxed{\quad
      G_s=\ker\{K_{2u}(X_s;\mathbf Z/p^s)
                         \longrightarrow K_{2u}(F_s;\mathbf Z/p^s)\}
       \quad}                                                     \tag{2}
```

determine all $2g$ slopes of $H^1_{\mathrm{cris}}(C/W(k))$, with multiplicity. The algorithm is in §10. The cutoff is a sufficient bound; no optimality is asserted.

The coefficients in (2) mean the cofiber of multiplication on K-theory. We do not replace (2) by the kernel of a map of ordinary integral quotients, or of completed spectra. In fact $G_s$ is abstractly $\operatorname{Pic}(X_s)/p^s$, by §6. The result may equally be read as an inverse theorem for that Picard quotient, or for the kernel on ordinary $K_0/p^s$, by rank and determinant on a Dedekind domain. What matters is that the same group is used throughout: the many observations come from different quotients of it.

We use a companion result, cited as **[A]**: [Exterior divisors, weighted Abel lattices and the first finite K₂ kernel](weighted-abel-lattices-and-first-k2-kernels.md), §§1–5. To make the input precise, if $B=L(\tau,\mu_N)$, then on the Artin ring $R_B=\mathcal O_B/(\tau^{N-2})$ the formal group $\widehat J$ has homogeneous parameters $\xi_j$, $1\le j\le N-2$, in blocks of dimensions $g_j=N-1-j$. **Pullback** by $a_c:z\mapsto cz$ acts by $c^{-j}$. The ring $R_B$ is naturally a $k$-algebra. Write

```math
\Xi_B=\{x\in\widehat J(\mathfrak m_{R_B}):
               \xi_j(x)\in(\tau^j R_B)^{g_j}\text{ for all }j\},
 \qquad \sigma\star x=a_{\sigma(\tau)/\tau}^*\sigma(x).
```

Theorem A of [A] identifies the $p$-localization of $\operatorname{Pic}(X_L)$ with the finite group

```math
\big(J(k_B)\{p\}\big)^{\operatorname{Gal}(B/L),\star}\ \oplus\
 \left(\widehat J(\mathfrak m_{R_B})/\Xi_B\right)^{\operatorname{Gal}(B/L),\star}.
```

Here braces denote the primary subgroup; $k_B$ is the residue field. This is the only geometric presentation of divisor relations needed below. Its second summand will be called the formal part, and the first the special part. Our first task is to turn the nonlinear cut $\Xi_B$ into linear data.

## 2. The forward formula

For a finite extension $k'/k$ write

```math
M_r(k')=H^1(C_{k'},W_r\mathcal O),\qquad
 M_{r,j}(k')=M_r(k')_{a_c^*=[c]^{-j}},\qquad 0\le j<N .
 \tag{3}
```

Use $p$-typical Witt vectors, length $r$, and Teichmüller lifts $[c]$. The character notation means eigenspaces after adjoining the roots, descended to $W_r(k')$. We set $M_0=0$. For an integer $x$, $\langle x\rangle$ denotes its residue in $[0,N-1]$.

Let $L/K$ be any finite extension, $e=e(L/K)$, $h=\gcd(e,N)$, $d=e/h,\ m=N/h$, and $D=d(N-2)$. Fix $\tau^N=\pi$. Write $B=L(\tau,\mu_N)$, and set

```math
S_L=\big(J(k_B)\{p\}\big)^{\operatorname{Gal}(B/L),\star},
 \qquad g\star x=a_{g\tau/\tau}^*g(x).
```

The deck scalar in a special-fiber expression is reduced. For each $1\le j<N$ write $j_i=\langle p^i j\rangle$. For $1\le b<D,\ p\nmid b$, put

```math
R(j,b)=\min\{i\ge0:\ b p^i\ge d\min(j_i,N-2)\}.
 \tag{4}
```

This is finite, and once the inequality holds it keeps holding. Indeed $j_{i+1}\le p j_i$, and the same upper bound holds with the indicated cap.

**Theorem B.** There is an isomorphism of finite abelian groups

```math
\boxed{\qquad
 P_L:=\operatorname{Pic}(X_L)\{p\}
 \ \simeq\ S_L\ \oplus\
 \bigoplus_{\substack{1\le j<N,\ 1\le b<D,\ p\nmid b\\
                              b\equiv dj\pmod m}}
                M_{R(j,b),j}(k_L).
 \qquad}                                                    \tag{5}
```

In particular every elementary divisor of every formal summand is obtained by a finite Witt vector calculation. The index $j=N-1$ must in general be kept: its tangent space is zero, not necessarily its higher Witt cohomology. There is **no** size restriction on $N$, no unramified hypothesis on $K$, and no tameness hypothesis on $L/K$.

The formal part depends only on $e$, $k_L$, and (3) over $k$; retaining $k_L$ here just repeats each abelian elementary divisor $[k_L:k]$ times. In contrast, the special term and the maps can depend on the field and the chosen morphisms of fields. The end of §5 explains how to compute the maps before making the noncanonical descent identifications in (5).

## 3. Typical arcs on a Jacobian

We give details to fix the indexing and avoid a variance ambiguity about the two Witt operators. Over a finite extension $k'/k$, put $R'=k'[T]/T^D$ and

```math
\mathcal A_D=\widehat J(T R')\simeq
             H^1(C_{k'},1+T\mathcal O_{C_{k'}}[T]/T^D).
 \tag{6}
```

The notation for the group of units on the right means constant term one. The map is the usual deformation-of-line-bundles map: the unit sequence is split on the constant scheme, and its kernel on Picard groups maps to the formal Jacobian. For a direct check of the isomorphism, induct along $k'[T]/T^{u+1}\to k'[T]/T^u$. The left side lifts by formal smoothness; for line bundles there is no $H^2(\mathcal O)$ obstruction, and constant global units lift (the global functions on each thickening are the base ring). On the two kernels the map is the tangent identification $H^1(C_{k'},\mathcal O)\otimes T^u$. This proves (6) without supposing the curve has a $k'$-point.

Use the Artin–Hasse exponential

```math
E_p(Z)=\exp\!\left(\sum_{u\ge0} Z^{p^u}/p^u\right).
```

Its coefficients are $p$-integral by the Euler product
$\prod_{p\nmid n}(1-Z^n)^{-\mu(n)/n}$, as follows by taking logarithms. For any $k'$-algebra, the map

```math
(x_{b,i})\longmapsto
            \prod_{p\nmid b,\ b<D}\ \prod_{b p^i<D}
                          E_p(x_{b,i}T^{b p^i})
 \tag{7}
```

is an isomorphism from $\prod_b W_{q_b}$ to the group of units with constant term one, where $q_b=\min\{i:b p^i\ge D\}$. Triangularity in the power of $T$ gives bijectivity. To see additivity, compute over a torsion-free universal ring first: the log coefficient at $T^{b p^i}$ is the $i$-th Witt ghost coordinate divided by $p^i$. The Witt addition identities descend to every test algebra by integrality. This proves the only typical decomposition needed below. In the usual language of Cartier curves, the operators of scaling by $c$ and of $V$ act on a typical arc by $T\mapsto cT$ and $T\mapsto T^p$, respectively; compare [Yang, §2.2, conventions and references to Cartier and Zink](https://arxiv.org/pdf/2611.41437#page=4). Formula (7) itself fixes these conventions here.

Apply $H^1$ to (7). On the summand $b$, substitution $T\mapsto cT$ is Witt multiplication by $[c]^b$. Indeed the $i$-th coordinate is multiplied by $c^{b p^i}$. A class divisible by $V^i$, where $V$ inserts $i$ initial zeros when iterated $i$ times, gives an arc in $T^{b p^i}$, meaning that all powers occurring are **multiples** of $b p^i$. If its next Witt digit in cohomology is nonzero, the leading term has precisely that exponent, by the tangent identification in (6).

Here and below the last assertion follows from

```math
0\longrightarrow M_{q-i}(k')
     \xrightarrow{\,V^i\,}M_q(k')
     \longrightarrow M_i(k')\longrightarrow0,\qquad 0\le i\le q .
 \tag{8}
```

It is exact because the truncation on global Witt sections is onto and $H^2(C,W_s\mathcal O)=0$ by the finite filtration with coherent additive factors. The first arrow is inverse-Frobenius semilinear over Witt constants. Scalar extension from $k$ to $k'$ identifies $W_q(k')\otimes_{W_q(k)}M_q(k)$ with $M_q(k')$. One proves this inductively from (8), using flatness of the unramified Witt extension and coherent base change at length one; on a $V^i$ piece the scalar transport includes the $i$-th power of Frobenius, an automorphism of the perfect field and its Witt rings.

After extension containing $\mu_N$ the idempotent projecting onto (3) is

```math
\frac1N\sum_{c\in\mu_N}[c]^j a_c^* .
```

It is invariant under the descent from the constant extension by permutation of the roots; equivalently these idempotents descend by the base-change assertion just proved. Verschiebung takes character $pj\bmod N$ to $j$, since $[c]V=V[c]^p$. In particular the successive digits of $M_{q,j}$, starting with digit zero, have dimensions over the residue field

```math
g_{j_i}=N-1-j_i\quad(j\ne0)
 \tag{9}
```

by the homogeneous tangent calculation of [A, §1]. The trivial sector is zero in all lengths by its vanishing in length one and (8).

## 4. The weighted cut is a Witt truncation

First work over a field of constants containing all the deck roots. Write a summand in (7), (3) in the variable $U=T^b$ as a typical arc $\gamma(U)$ of character $j$. The identity

```math
a_c^*\gamma(U)=\gamma(c^{-j}U)
 \tag{10}
```

follows from Teichmüller multiplication in (7). In any homogeneous parameters $\xi_l$, a term of degree $v$ in this arc can occur in block $l$ only if $l\equiv v j\bmod N$.

Cut the arc group by the subgroup $\Xi$ requiring the block $l$ to have order at least $dl$ in $T$. Suppose a nonzero typical component first appears at digit $i$, i.e. has zero truncation through length $i$ but not through length $i+1$. By (6)–(10) the initial exponent is $b p^i$ and its nonzero block is $j_i$. If $i<R(j,b)$, this term violates the cut. If $i\ge R(j,b)$, all terms are allowed. In detail, if $bp^i\ge D$ there is nothing to check. Otherwise $bp^i\ge d j_i$ whenever this is the first nonzero digit, since block $N-1$ has dimension zero. Every later term has exponent $b p^i v$, $v\ge1$, in a block $l$ with $l\equiv v j_i\bmod N$, so $l\le v j_i$ and the term has order at least $dl$.

This componentwise test gives precisely the quotient, not just its associated graded. Remove all components individually in $\Xi$ by the subgroup law. Of those remaining, take the smallest leading exponent. It determines the pair $(b,i)$ uniquely by prime-to-$p$ factorization. Different $j$'s at this exponent land in different blocks since $p$ is invertible modulo $N$. Their leading terms cannot cancel, and the group law at the minimum exponent is additive. The resulting class is not in $\Xi$. We have proved

```math
\mathcal A_D/\Xi
       \ \simeq\ \bigoplus_{\substack{p\nmid b,\ 1\le b<D\\1\le j<N}}
                                   M_{R(j,b),j}(k') .
 \tag{11}
```

In particular a difficult nonlinear cutoff on the full formal group has been replaced by an ordinary initial segment of the Witt digits separately on each component.

## 5. The action in a field extension

Choose a uniformizer $\varpi_L$. After enlarging the constants unramifiedly, take $\alpha^N=\pi/\varpi_L^e$ and include $\mu_N$. Choose $T^m=\varpi_L$, with $\tau=\alpha T^d$ (adjust $\alpha$ by a deck root if necessary). In this paragraph $T$ denotes the uniformizer before reduction as well as its image afterwards. Over this unramified extension, adjoining $\tau$ is exactly adjoining $T$, since $\gcd(d,m)=1$. Write $B'$ for the resulting field and $k'$ for its residue field. The map

```math
k'[T]/T^D\xrightarrow{\ \sim\ }
                       \mathcal O_{B'}/(\tau^{N-2})
```

uses the canonical coefficient field in the equicharacteristic Artin quotient. The lengths agree and the displayed map is onto by successive expansion in $T$. The cut of §4 is exactly that of [A, (2)].

We may compute the fixed-point description [A, (3)] using $B'$ in place of $B$. Indeed the same proof applies after any further unramified enlargement: the inertia is still prime to $p$, and the positive depth graded terms after inertia are semilinear vector spaces for residual descent. Their first cohomology vanishes by the normal basis theorem, so the same is true of the complete kernel by lifting one depth at a time. In particular a possible factor $p$ in $[k':k_L]$ causes no difficulty.

Inertia over $L$ acts by $T\mapsto cT,\ c\in\mu_m$, and the deck factor in the twisted action is $a_{c^d}^*$. By (7) and (10), on the $(b,j)$ summand the action is multiplication by $[c]^{b-dj}$. It fixes the entire summand if $b\equiv dj\bmod m$, and otherwise fixes zero since a nontrivial prime-to-$p$ root differs from 1 by a unit. A lift $\varphi$ of the residual Frobenius may be chosen to fix $T$: the adjoining equation is totally ramified over the unramified constants. It acts by the coefficient automorphism times $[\bar u]^{-j}$, with $u=\varphi(\tau)/\tau=\varphi(\alpha)/\alpha\in\mu_N$. The cocycle has norm one. Multiplicative Hilbert 90 on $k'/k_L$ supplies $v\in k'^\times$ with $\varphi(v)/v=\bar u^{\,j}$; multiplication by $[v]$ untwists this coefficient action in all lengths. Taking ordinary invariants now gives $M_{R,j}(k_L)$ by (8) and faithfully flat unramified descent. This proves (5), and explains why the Smith isomorphism alone is **not** a prescribed choice of compatible transition maps.

**Computing maps without choosing splittings.**

Here is a more precise version of the finite-data assertion. Retain (11) before descent, the actual constant-field actions from this section, and the special points. A morphism between two such finite Artin rings sends the coefficient field by its residue-field map and sends the parameter $T$ to a polynomial $u(T')$ with zero constant term satisfying $u(T')^D=0$. In (6) use this substitution on the group of units. On the two sides of the substitution use (7), followed by the idempotents for (3). Include the specified deck transformation when comparing two charts. Finally project to (11). For a restriction of constant fields this is the desired map since the same $\tau$ gives both cuts. A conjugation has the same description with the indicated twist. Norm is the sum of conjugates after restriction to a common normal extension, followed by inverse restriction on its image as in [A, §5]. In particular no arbitrary multiplicative Hilbert 90 choice has been slid through a substitution.

For use with just linear data rather than line bundles, every finite component of the substitution in Witt coordinates is computable from Witt Frobenius, Verschiebung, truncation and Witt scalars. To check this, extend all constants to a common perfect finite field and consider a polynomial additive homomorphism $W_u\to W_v$ obtained from (7), a parameter substitution, and its inverse expansion on the target. First suppose $u\ge v$. The first output coordinate is an additive polynomial in the first input coordinate alone. Indeed it vanishes on $pW_u$, and in characteristic $p$ the map $p$ has fpqc image all vectors with initial digit zero (insert zero after componentwise $p$-power and truncation). It thus factors through the first digit. One can equally test the identity on an algebraic closure and use the polynomial identity on affine space. A one-variable additive polynomial over a field of characteristic $p$ is a sum $\sum_i c_i X^{p^i}$ by the binomial theorem. Subtract the corresponding sum of $[c_i]F^i$ composed with truncation, where $F$ acts by componentwise $p$-power. The difference factors uniquely through insertion of an initial zero, and induction proves the assertion. When $v>u$, the first $v-u$ digits of every output vanish: $p^u$ kills the output, and one can test this in the reduced universal polynomial ring. Remove these zero digits and apply the preceding argument. All assertions pass to $H^1$ by functoriality. A coefficient-field automorphism is recorded separately. To implement a quotient map in (11) one lifts a representative to the finite original length in (7) using (8); independence follows from preservation of the cut, not from a splitting of (8).

## 6. The actual groups on the generic open

We verify the identification

```math
G_s\simeq\operatorname{Pic}(X_s)/p^s .
 \tag{12}
```

We give the details since using the kernel of an integral model at this step would be a different assertion. Set $q=p^s$. The completed constant extension $A\otimes_{\mathcal O_K}\mathcal O_{L_s}$ is complete local, excellent, normal and integral of dimension two, by [A, §2]. In particular $X_s$ is regular, integral and affine of dimension one. Its residue characteristic at horizontal points is zero. By [Gabber–Orgogozo, Theorems 1.2 and 6.1](https://arxiv.org/pdf/0706.0671#page=15), the étale $p$-cohomological dimensions of $X_s,F_s$ are at most three; the special residue field of the completed ring is finite.

For $Y=X_s,F_s$, let $M_j^{\mathrm{mot}}(Y;q)$ be the derived reduction modulo $q$ of the motivic complex of weight $j$. The motivic filtration of $K(Y;\mathbf Z/q)$ has layers $M_j^{\mathrm{mot}}(Y;q)[2j]$, starts in weight zero and has increasingly connective tails by [Bouis, Theorem 4.46, Proposition 4.49, Corollary 4.55](https://arxiv.org/pdf/2412.06635#page=45); reduction is an exact finite cofiber. For $j>0$ the local bound on every local ring of $Y$ is degree at most $j$, by [Bouis, Corollary 2.10 and Theorem 3.27](https://arxiv.org/pdf/2507.16501#page=7) and dimension at most one, also after reduction. Since $p$ is invertible, [Bouis, Corollary 5.6](https://arxiv.org/pdf/2412.06635#page=58) gives comparison with étale coefficients $\mu_q^{\otimes j}$ through degree $j$. This holds on Zariski stalks by [finitarity, Corollary 4.59](https://arxiv.org/pdf/2412.06635#page=49) and étale continuity. The motivic complex on the Zariski site is therefore the truncation through $j$ of the derived direct image under the change of sites. In degree $j+1$ its global cohomology injects into the corresponding étale group, and higher groups vanish by dimension. Thus all positive layers in cohomology are concentrated in degrees 0 through 3. Weight zero has no cohomology in negative degrees.

In total K-degree $2u$ only weights $u,u+1$ can consequently contribute. More explicitly, the $\pi_{2u+1}$ of layer $u$ is zero; all layers of weights $\ge u+2$ have both $\pi_{2u}$ and $\pi_{2u-1}$ zero. The group $K_{2u}(Y;\mathbf Z/q)$ contains $H^2_{\mathrm{\acute et}}(Y,\mu_q^{\otimes(u+1)})$ naturally with quotient a subgroup of $H^0_{\mathrm{\acute et}}(Y,\mu_q^{\otimes u})$. We need no lifting assertion for the latter edge. Restriction to $F_s$ on this last group is injective. Trivialize $u$ twists by a primitive $q$-th root of unity in $L_s$. Kummer theory now gives (12) since $H^2_{\mathrm{\acute et}}(X_s,\mathbf G_m)$ injects into the group over its function field. For this injectivity, the étale divisor sequence for the generic inclusion $\iota$ has quotient the direct sum of closed-point copies of $\mathbf Z$, with zero $H^1$, and $R^1\iota_*\mathbf G_m=0$ by Hilbert 90. This also proves (12) at two without a Moore-spectrum product choice.

We use [A, §4] for finiteness of the Picard group after localization at $p$. Thus (12) amounts to the quotient by $p^s$ of $P_s=\operatorname{Pic}(X_s)\{p\}$. Define $\ell_s(t)=\log_p|G_s/p^tG_s|$. In particular, for $0\le t\le s$,

```math
\ell_s(t)=\log_p|P_s/p^t| .
 \tag{13}
```

## 7. A lattice and its two filtrations

Write $\lambda_i$ for the crystalline slopes of $H^1(C)$, with the normalization $v_p(p)=1$ per absolute Frobenius. Set $\nu_i=1-\lambda_i$. Write $f=[k:\mathbf F_p]$, $W=W(k)$, and let

```math
M=\lim_r H^1(C,W_r\mathcal O_C).
```

Here $W_r$ denotes $p$-typical Witt vectors. Let $F,V$ denote Frobenius and Verschiebung on $M$, with $FV=VF=p$. Passing to the limit in (8), $V$ is injective, $M/V^r M=H^1(C,W_r\mathcal O_C)$, and $M$ is complete for this filtration. The limit is the usual $H^1(C,W\mathcal O_C)$: the finite Witt sheaves have vanishing higher cohomology on affine opens by their coherent additive filtration, their sections there have surjective truncations, and likewise $H^0(C,W_r\mathcal O)=W_r(k)$ is a surjective tower. Thus the derived limit gives the ordinary sheaf and no degree-one correction.

For clarity, two bounds giving integral control are

```math
V^{2gt}M\ \subset\ p^tM\ \subset\ V^tM .
 \tag{14}
```

Only the first needs proof. By the Artin–Hasse decomposition (6)–(7), $M$ is the first typical summand of the group of arcs of the formal Jacobian, and $V$ substitutes $T^p$ for $T$ in this summand. The map $[p^t]$ on the formal Jacobian is finite faithfully flat: complete the finite flat isogeny of the Jacobian at the target identity and take its source factor at the identity. Its kernel is local of length at most $p^{2gt}$, so the $2gt$-fold relative Frobenius annihilates it. This Frobenius therefore factors through $[p^t]$; one may use faithfully flat descent, since the two projections of the fiber product differ by a kernel point. The descended map is a homomorphism and hence commutes with multiplication by $p^t$. Apply the assertion to the inverse $2gt$-fold Frobenius twist, possible since $k$ is perfect. Every arc obtained by replacing $T$ by $T^{p^{2gt}}$ is the relative Frobenius of the arc with inverse-twisted coefficients. It is consequently a $p^t$-multiple, and one can project the preimage to the first typical summand. This gives (14).

No nonzero arc is killed by $p$: a map from the reduced formal disk to a finite local kernel factors through its residue point. Thus $M$ is torsion free, and (14) gives $p$-adic completeness and finite length of $M/p$. Lifting generators successively shows $M$ is finite free over $W$. By the smooth proper slope comparison [Berthelot–Bloch–Esnault, (1.1)](https://arxiv.org/pdf/math/0510349#page=2), $M[1/p]$ with $F$ is $H^1_{\mathrm{cris}}(C)[1/p]_{<1}$. In particular its rank $H$ is at most $2g$. The valuations of the eigenvalues of $V^f$, divided by $f$, are exactly the positive $\nu_i$. Indeed $V^f=p^f(F^f)^{-1}$. They are in $[1/(2g),1]$ by (14), and sum to $g$ because the length of $M/VM$ is $g$. We use here the usual slopes in $[0,1]$ of a smooth proper curve, with the $<1$ piece just identified; equivalently the remaining slopes are 1 by the degree-one crystalline bounds.

Decompose $M=\bigoplus_{j=1}^{N-1}\mathcal M_j$ by the characters $a_c^*=[c]^{-j}$ of the deck group as in (3). For $r,t\ge1$, set

```math
\begin{split}
   A_{r,j}(t)&=\operatorname{length}_W\operatorname{im}
       \{V^{r-1} \mathcal M_j\longrightarrow M/(V^rM+p^tM)\},\\
   B_{r,j}(t)&=A_{r,j}(t)-A_{r+1,j}(t),\qquad g_j=N-1-j.
 \end{split}                                                    \tag{15}
```

The images are vector spaces over $k$: multiplication by $p$ raises the $V$-power. Applying $V$ maps one image semilinearly onto the next. Consequently each $B_{r,j}$ is a nonnegative integer, $A_{1,j}=g_j$, and

```math
\sum_r B_{r,j}=g_j,\qquad B_{r,j}=0
                              \quad\text{unless }t\le r\le2gt .
 \tag{16}
```

This follows from (14) and $M/VM=H^1(C,\mathcal O_C)$. Notice that $j$ in (15) indexes the digit **before** applying $V^{r-1}$; its image lies in character $p^{1-r}j\bmod N$. This indexing is what permits a positive count.

## 8. Counting primitive arcs

Set $d_s=e(L_s/K)/N$, an integer since $\tau\in L_s$. We first establish

```math
k_{L_s}=k_{L_{s_0}},\qquad
          d_s=d_{s_0}p^{s-s_0},\qquad d_{s_0}\le p^{s_0}
                    \qquad (s\ge s_0).
 \tag{17}
```

Let $E$ be the maximal unramified extension of $\mathbf Q_p$ in the chosen closure. Then $[EK(\tau):E]=Ne(K/\mathbf Q_p)$. Its intersection with $E(\mu_{p^\infty})$ has degree dividing that number. The corresponding subgroup of $\mathbf Z_p^\times$ therefore contains $1+p^{s_0}\mathbf Z_p$: use the procyclic subgroup $1+p\mathbf Z_p$ for odd $p$ and $1+4\mathbf Z_2$ at two. Here $p\nmid N$. Hence $EL_{s+1}/EL_s$ has degree $p$ on this tail. This is the ramification degree of $L_{s+1}/L_s$, whose total degree is at most $p$. This gives the first two claims. The last follows from $d_{s_0}=e(L_{s_0}/K(\tau))\le[\mathbf Q_p(\mu_{p^{s_0}}):\mathbf Q_p]$.

For any finite extension $L$ containing $\tau$, put $d=e(L/K)/N$, and write $P_L^{\mathrm{for}}$ for the formal summand of [A, (3)]. Write

```math
U(d,t)=\frac{1}{[k_L:\mathbf F_p]}
                  \log_p|P_L^{\mathrm{for}}/p^t|.
```

We claim the exact formula

```math
\begin{split}
 U(d,t)
    &=\sum_{j=1}^{N-2}\sum_{r\ge1} A_{r,j}(t)
       \left(\left\lceil\frac{dj}{p^{r-1}}\right\rceil
                        -\left\lceil\frac{dj}{p^r}\right\rceil\right)\\
    &=d\sum_{j=1}^{N-2} jg_j
                -\sum_{j=1}^{N-2}\sum_{r\ge1}
                          B_{r,j}(t)\left\lceil\frac{dj}{p^r}\right\rceil .
 \end{split}                                                     \tag{18}
```

Indeed Theorem B has $m=1$ since $N\mid e(L/K)$. In a summand with initial deck index $i$ and primitive integer $b$, the contribution of digit $r$ (counting the initial digit as 1) to the length **after reduction by $p^t$** is exactly $A_{r,j}(t)$, for $j=\langle p^{r-1}i\rangle$. This follows by mapping the quotient of length $r$ to that of length $r-1$ in the same initial character in $M/(V^r M+p^tM)$. The digit is present precisely for $bp^{r-1}<dj$ when $j\le N-2$. The previous digits then all pass their cuts, by monotonicity in (4). Index $j=N-1$ contributes zero to this length, even though the initial index $i=N-1$ is not to be excluded. For a given $r,j$ the initial index is unique. Positive integers $b$ prime to $p$ satisfying the inequality number exactly the difference of ceilings in (18). The coefficient extension in Theorem B accounts for the residue degree. The second equality is finite summation by parts.

## 9. A separation argument for semilinear lattices

Set $T_0(t)=0$, and put

```math
T_r(t)=\operatorname{length}_W M/(V^rM+p^t M).
```

Equation (15) gives

```math
T_r-T_{r-1}=\sum_j A_{r,j},\qquad
        2T_r-T_{r-1}-T_{r+1}=\sum_j B_{r,j}\ge0 .
 \tag{19}
```

We keep $t$ fixed when taking these differences.

**Separation lemma.** Let $H=\operatorname{rank}_W M\le2g$. If $r,t$ are positive integers and

```math
|r\nu_i-t|> H \quad\text{for every }\nu_i>0,
```

then

```math
T_r-T_{r-1}=T_{r+1}-T_r=\sum_{0<\nu_i<t/r}\nu_i .
 \tag{20}
```

In particular every $B_{r,j}(t)$ is zero. There is no residue-degree factor in the separation width.

**Proof.** We first make the matrix of $V$ upper triangular with diagonal valuations in increasing order. The change of lattice used here is only integral scalar extension followed by an integral basis change. To see this, pass first to $W(\bar k)$, with Frobenius $\sigma$. On the rational space apply the [Dieudonné–Manin classification, Kedlaya, Definition 3.1 and Theorem 3.2](https://arxiv.org/pdf/1606.01321#page=5) to $F$. In a standard block of slope $a/b$, $F$ cycles $b$ basis vectors and multiplies by $p^a$ when wrapping. Adjoin one root $\varpi^l=p$ with $l$ divisible by all block lengths and extend $\sigma$ to fix $\varpi$. With the standard basis indexed from 0, multiply the $i$-th vector by $p^{-ia/b}$. Then $F$ is $p^{a/b}$ times the cycle with coefficient Frobenius. The latter admits a fixed basis: take vectors with coordinates $x,\sigma x,\ldots,\sigma^{b-1}x$ for lifts of an $\mathbf F_p$-basis of $\mathbf F_{p^b}$ in the unramified degree-$b$ integers. Their reductions are independent by the Moore determinant, or by the root count for an additive polynomial of degree at most $p^{b-1}$. Thus the rational space has a full flag of lines in successive quotients on which $V=pF^{-1}$ has the desired valuations. Order the lines by increasing $V$-slope. Intersect this flag with the original extended lattice. Each intersection is saturated, so an integral basis adapted to the flag exists. On each rank-one quotient a rescaling does not change the diagonal valuation because $\sigma$ preserves valuation. Lengths after extension are taken with $v_p(p)=1$, or equivalently divided by the ramification degree.

Write the extended lattice as $U\oplus Z$, with $U$ spanned by the first $i$ basis vectors for which $\nu<t/r$. The matrix is block upper triangular; denote its diagonal operators by $V_U,V_Z$ and its upper-right operator by $B$. The quotient $Z$ is identified with the chosen complement as a module, not as an isocrystal. In this proof a missing block imposes no condition. If $U\ne0$ let $\alpha$ be its largest slope. If $Z\ne0$ let $\beta$ be its least slope.

The entries of $V_Z^{r-1}$ have valuation at least $(r-1)\beta-(H-i-1)$. Indeed at most $H-i-1$ entries in any nonzero product can be strictly above the diagonal; each such step loses at most one from the lower bound, since $V$ is integral and $\beta\le1$. Similarly the entries of $V_U^{-r-1}$ have valuation at least $-(r+1)\alpha-(i-1)$: the inverse on this block has all entries of valuation at least $-1$, because $pV^{-1}=F$ is integral. Semilinear twists do not change any valuation. The separation condition therefore gives

```math
V_Z^{r-1} Z\subset p^tZ,\qquad p^tU\subset V_U^{r+1}U .
```

For $j=r-1,r,r+1$, let $W_j=\operatorname{pr}_U V^j M$ over the extended ring. Then

```math
V^j M+p^t M=W_j\oplus p^tZ .
```

Indeed the $Z$-part is inside $p^t Z$, and $W_j$ contains $V_U^j U\supset p^tU$. Moreover $W_{j+1}=V_U W_j$ for $j=r-1,r$: the discrepancy in the upper component is $B$ applied to a vector in $p^t Z$. It lies in $p^tU$, contained both in $W_{j+1}$ and in $V_U W_j$ via $V_U^{j+1}U$. Hence the two successive length differences equal the valuation of the determinant of $V_U$, namely the sum in (20). This proves the lemma.

By the same classification, if a positive $\nu=a/b$ is in lowest terms, its multiplicity is divisible by $b$, and $b\le H$. In particular every partial sum taken at a strict slope gap is an integer. This also follows by (20) with a large common dilation of $r,t$.

## 10. Inverting the single group

Recall that $p^{k_*}>g$. Sort the distinct fractions

```math
\mathcal A=\{\,a/b: 0\le a\le b,\quad 1\le b\le 2g,\quad
                                  a,b\in\mathbf Z\,\}.
```

For every consecutive pair use its midpoint $x$; the first is $x_0=1/(4g)$. Choose $s$ as in (1). For $x$ in this list put $t_x=\lfloor sx\rfloor$ and $t_0=t_{x_0}$. All these indices lie between 1 and $s$. The quantities $\ell_s(t)$ for $0\le t\le s$ are read directly from $G_s$, with $\ell_s(0)=0$.

Write $F_*=[k_{L_{s_0}}:\mathbf F_p]$; for an integer $b$ write $[b]_m$ for its least nonnegative residue modulo $m$. Define a corrected difference

```math
R_x=
 \begin{cases}
   \ell_s(t_0)-\ell_s(t_x), & F_*\le 2g,\\
   \displaystyle\ell_s(t_0)-\ell_s(t_x)
        +\sum_{t_0<r\le t_x}
                 [\,\ell_s(r)-\ell_s(r-1)\,]_{F_*}, & F_*>2g.
 \end{cases}
```

Then $F_*\mid R_x$, and the reconstruction formula is

```math
\boxed{\qquad\left[R_x/F_*\right]_{p^{k_*}}
                  =\sum_{0<\nu_i<x}\nu_i .\qquad}               \tag{21}
```

At an interior fraction $v$, the jump divided by $v$ gives the multiplicity of slope $1-v$; $g$ minus the last value gives the multiplicity of slope zero, and the missing entries in the list of length $2g$ all have slope one.

**Proof.** By (17) and the fact that $\tau\in L_s$, the special summand is $S=J(k_{L_{s_0}})\{p\}$. For $F_*\le 2g$ the Weil bound gives

```math
\log_p|S|\le 2g\log_p(1+p^{F_*/2})
             \le g F_*+2g\le 2g^2+2g<t_0,
```

where the final inequality follows from (1). Thus its contribution cancels in the first case. For $F_*>2g$, successive increments of $\log_p|S/p^r|$ are between 0 and $2g$ by the order of the geometric $p$-torsion group scheme. Successive increments from the formal summand are multiples of $F_*$ by (18). Hence the residues in the second case recover exactly the increments of the special term, regardless of its exponent. In either case

```math
R_x/F_* = U(d_s,t_0)-U(d_s,t_x).
```

The distance of $x$ to any $\nu_i>0$ is at least $1/(8g^2)$, since all these slopes occur in $\mathcal A$ by §9. Thus (1) puts every integer in
$[s-C_1-k_*,s+C_1+k_*]$ in the region $|r\nu_i-t_x|>2g$ for every positive $\nu_i$: the floor costs at most 1 and moving from $s$ to $r$ costs at most $C_1+k_*$. In particular $s\nu_i<t_x$ is equivalent to $\nu_i<x$.
In this interval all $B_{r,j}(t_x)$ vanish. For $r<s-C_1-k_*$, the integer $d_sj/p^r$ is divisible by $p^{k_*}$ by (17). For $r>s+C_1+k_*$ its ceiling is 1. Also $p^{k_*}\mid d_s$. Consequently (18) and (19)–(20) give

```math
U(d_s,t_x)\equiv -\sum_{r>s,j}B_{r,j}(t_x)
    =-(T_{s+1}(t_x)-T_s(t_x))
    =-\sum_{0<\nu_i<x}\nu_i\pmod{p^{k_*}} .
```

The last sum is zero at the first midpoint. It is always an integer between 0 and $g$, so reducing the difference to the least nonnegative residue proves (21).

In particular, two such curves with the same ground data and different Newton polygons cannot have isomorphic groups (2) even at a **single** common layer satisfying (1). One does not have to identify corresponding elements in different groups, or retain any action of the ground field.

## 11. Equal orders at every layer, different groups at the second

Take $p=13,\ K=\mathbf Q_{13},\ \pi=-13,\ N=4$. Consider the two forms

```math
P_0=x^4+y^4,\qquad P_1=y(x^3+xy^2+4y^3).
```

Both have simple roots, the second because the cubic has discriminant $-436\not\equiv0\pmod{13}$ and the root at infinity is simple. Their common genus is 3. For every $s\ge1$ the two groups (2) have the **same order**

```math
13^{12\cdot13^{s-1}-3}.
```

Yet at $s=2$, for $C_m$ denoting a cyclic group of order $m$, they are

```math
\begin{array}{c|c|c}
       & G_2 & \text{crystalline slopes with multiplicities}\\ \hline
   P_0 & C_{13}^{135}\oplus C_{169}^{9} & 0^{(3)},1^{(3)}\\
   P_1 & C_{13}^{145}\oplus C_{169}^{4} & 0^{(2)},(1/2)^{(2)},1^{(2)} .
 \end{array}
```

Thus even the entire sequence of group orders is less informative than the single abstract group in Theorem A. For this pair the general bound (1) is far from necessary.

**Verification.** A twelfth root of $-13$ lies in $\mathbf Q_{13}(\mu_{13})$: for $\lambda=\zeta_{13}-1$, the ratio $-13/\lambda^{12}$ is 1 modulo $\lambda$ by the cyclotomic equation, so take a twelfth root of the unit by Hensel. The fourth roots of unity are in the ground field. Hence $L_s=\mathbf Q_{13}(\mu_{13^s})$, $F_*=1$, and $d=d_s=3\cdot13^{s-1}$.

On the tangent blocks $j=1,2$, the matrices of Frobenius are, up to transposing the first block,

```math
\begin{array}{c|c|c}
        & j=1 & j=2\\ \hline
 P_0 & \begin{pmatrix}6&0\\0&6\end{pmatrix} & 7\\[2pt]
 P_1 & \begin{pmatrix}3&6\\9&10\end{pmatrix} & 0 .
 \end{array}
```

Indeed the hypersurface sequence identifies $H^1(\mathcal O_C)$ with $H^2(\mathbf P^2,\mathcal O(-4))$; on the latter the induced map takes thirteenth powers and multiplies by $(z^4-P)^{12}$, by the map of hypersurface sequences. In the negative monomials $x^{-a}y^{-b}z^{-j}$ with $a+b+j=4$, retaining $z^{-j}$ selects $3j$ powers of $z^4$, with scalar $\binom{12}{3j}(-1)^{12-3j}=1\bmod13$. Read the coefficients in degrees $12,11,25,24$ of $P(x,1)^9$ and degree $12$ of $P(x,1)^6$, respectively.

Neither curve has a nonzero rational $13$-torsion point on its Jacobian. Indeed both curves have a rational point (use $[1:0:1]$ and $[1:0:0]$, respectively). A rational line bundle of order 13, represented by a divisor $D'$ with $13D'=\operatorname{div}(a)$, would give a nonzero regular Cartier-fixed differential $da/a$. It is regular by the divisibility of all orders, and nonzero since otherwise $a$ would be a thirteenth power over the perfect constant field. But none of the matrices has eigenvalue 1; over the prime field Cartier is dual to Frobenius under Serre duality, as in [Achter–Howe, §§2.2–2.4](https://arxiv.org/pdf/1710.10726#page=5). This proves that the special summand is zero.

Since $13\equiv1\bmod4$, each block of the lattice of §7 is stable under $F,V$. An invertible tangent matrix implies $F$ is onto on that block, by successive lifting in the complete $V$-filtration using $FV=VF$. Thus $V\mathcal M_j=p\mathcal M_j$ there. The $j=3$ block vanishes by separation. On $P_1$, the $j=2$ block satisfies $F\mathcal M_2\subset V\mathcal M_2$, whence $p\mathcal M_2\subset V^2\mathcal M_2$. Its rank is at least 2, since $\mathcal M_2/V\mathcal M_2$ has length 1. It is at most 2: the $j=1$ block already contributes two slopes zero, hence there are at least two slopes one by crystalline Poincaré duality. They are absent from $M[1/p]$. This forces equality of ranks and $p\mathcal M_2=V^2\mathcal M_2$, giving the two half slopes and the displayed slope lists.

Consequently (18) gives, with $p=13$ and $1\le t\le s$,

```math
\begin{split}
    \ell_{s,0}(t)&=4d-2\lceil d/p^t\rceil-\lceil 2d/p^t\rceil,\\
    \ell_{s,1}(t)&=4d-2\lceil d/p^t\rceil-\lceil 2d/p^{2t}\rceil.
 \end{split}
```

In fact $B_{r,1}$ is concentrated at $r=t$ with mass 2, and $B_{r,2}$ at $r=t$ or $2t$ respectively with mass 1. At $t=s$ both lengths are $4d-3$. At $s=2$, the two first-quotient lengths are 144 and 149, with common total length 153. This gives the stated elementary divisors.
