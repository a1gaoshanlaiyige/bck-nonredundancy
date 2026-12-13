# A quadratic jump in every characteristic, without a product decomposition
## Dihedral signs, an integral parity constraint and a flat Walsh transform

> **导读**　上篇的单个几何单例子对特征有同余限制。这里把二次扩域的无界跳跃做到任意特征，包括特征二。两份本来相互独立的信号，被一个四坐标的偶校验条件锁到同一奇偶性。本文为研究稿，未经同行评议。

Let $X/\mathbf F_Q$ have characteristic p. Define $J_t$ as the least positive integer j for which the arithmetic Tate classes on the first j self-powers generate those on all self-powers over $\mathbf F_{Q^t}$. We work in rational $\ell$-adic cohomology for $\ell\ne p$, allowing linear combinations, cup products, and homomorphism pullbacks and pushforwards over that field. Intermediate powers are unrestricted and no arbitrary correspondences are given as inputs.

In the [single-factor cubic example](geometrically-simple-cubic-amplification.md) we needed $p\equiv1\bmod3$. For quadratic extensions the following construction works even in characteristic two.

**Theorem.** For every prime p and odd $s\ge5$, set $N=2^s,\ T=2^{(s-1)/2}$. Over some finite field of characteristic p there is an ordinary, geometrically simple, principally polarized abelian variety X with

```math
\dim X=128N(N-1),\qquad
 J_t=
 \begin{cases}
    1& t\text{ odd},\\
    J_2& t\text{ even},
 \end{cases}
 \qquad \frac T8\ <\ J_2\ \le\ \frac T4 .                         \tag{1}
```

Its distinct Frobenius roots remain distinct under all positive powers, and no new homomorphisms of powers appear over the algebraic closure. The splitting field has solvable Galois group of derived length at most three.

In particular $J_2/J_1$ grows like the fourth root of the dimension along this sequence. This is not an optimality claim for geometrically simple varieties. The question is about generation of invariant cohomology and not whether the classes are algebraic.

There are two separate difficulties. First, when p does not split in the Gaussian field, a twist by the imaginary unit cannot be made constant on all orientations of a split-prime model. We instead use a prime with reflection as decomposition group. Second, a dihedral representation can produce two independent copies of a large obstruction. Killing one parity between them need not remove the obstruction from the original field. A four-coordinate auxiliary space will make each nonconstant signal test the **same** parity.

## 1. The group and the sign table

Use $H=\mathbf F_N,\ m=N-1$, with generator a of $H^\times$. Write $\psi(x)=(-1)^{\operatorname{Tr}_{H/\mathbf F_2}(x)}$. Indices j and e run modulo m. Choose an $\mathbf F_2$-linear functional l on H, nonzero and vanishing on $1,a,a^2$. Put

```math
E=\{e:l(a^e)=1\}.
```

This set has $N/2=T^2$ elements and avoids $0,1,2$. Choose signs $\sigma_e$ so that

```math
\left|\sum_{e\in E}\sigma_e\psi(a^e x)\right|=T
                    \qquad(x\in H).                                 \tag{2}
```

Indeed, on the affine hyperplane $l=1$, in any affine coordinates $u_1,\ldots,u_{s-1}$, take the sign with exponent $u_1u_2+u_3u_4+\cdots+u_{s-2}u_{s-1}$. Each pair contributes a sum of absolute value two after adding any linear term.

Let $D=\langle R,S:R^4=S^2=1,SRS=R^{-1}\rangle$ be the group of order eight. On vertices $n\in\mathbf Z/4$ it acts by $Rn=n+1,\ Sn=-n$. We also use

```math
W=\{w\in\mathbf F_2^4:\ \sum_{t=0}^3w_t=0\},\qquad
 \chi_t(w)=(-1)^{w_t}.
```

On the four coordinate characters, now using inverse substitution, the actions are $R\chi_t=\chi_{t+1}$ and $S\chi_t=\chi_{-1-t}$. These are the actions by the corresponding coordinate permutations on W. Note the different reflection axes of the two actions. Put

```math
U=H\oplus W\oplus\mathbf F_2,\qquad
  G^+=U\rtimes(C_m\times D).
```

The cyclic group acts on H by $x\mapsto a^j x$, and D on W as above. The last bit d is fixed. The order of $G^+$ is $128Nm$.

Define a sign function on $G^+$ using the four vertices $D/\langle S\rangle$, so it is right S-invariant. At each $(x,w,d,e)$ encode its values $s_0,s_1,s_2,s_3\in\{1,-1\}$ by

```math
P=\tfrac12(s_0+s_1+s_2+s_3),\quad
   Q'=\tfrac12(s_0-s_1+s_2-s_3),\quad
   A=\tfrac12(s_0-s_2+\mathrm i(s_1-s_3)).
```

Here $\mathrm i=\sqrt{-1}$; the symbol $Q'$ is a table entry, not a field size. We give the entire table below. Let $\Delta=\mathbf1_{x=0,w=0}$. Choose distinct nonzero $b,c\in H$ and let $\Delta_b,\Delta_c$ be the corresponding indicators at $(b,0),(c,0)$.

* At $e=0$ take

```math
A=\Delta,\quad
     P=\Delta+2(-1)^d\Delta_b+2(1-\Delta-\Delta_b-\Delta_c),
     \qquad Q'=-\Delta+2(-1)^d\Delta_c.
```

* At $e=1,2$ use $A=(-1)^{e-1}\mathrm i\,\mathbf1_{d=0}$. For $d=0$ take $(P,Q')=(1,1)$; for $d=1$ take $(2,0)$.
* At $e\in E$ put

```math
A=\sigma_e\psi(x)\frac{1+\mathrm i}{2}
                       \bigl(\chi_0(w)+\mathrm i\chi_1(w)\bigr),
         \qquad P=1,\qquad Q'=\chi_0(w)\chi_1(w).
                                                                    \tag{3}
```

* Elsewhere use $A=0,\ (P,Q')=(2,0)$.

These data do give signs: the even pair has sum $P+Q'$ and difference $2\Re A$, the odd pair sum $P-Q'$ and difference $2\Im A$. In (3) the standard entry is either a real or imaginary unit. The choice of the other two entries tracks which of the two it is. Denote the resulting function by $\mathcal S$.

## 2. The two scalar equations

Consider an integer relation among the left translates of $\mathcal S$. Write its coefficients as $x_{j,n}(h,w,d)$ for the label with multiplier $(j,R^n)$ and $y_{j,n}(h,w,d)$ for $(j,R^n S)$. The field variable in these coefficients is denoted h to avoid confusion with the output variable x. Translation acts by inverse substitution: at cyclic index k the input index is $e=k-j$; subtract the translation and apply $a^{-j}$ on H and the inverse dihedral element on W. The vertex undergoes the same inverse dihedral operation but in its vertex action.

We claim that at each point and j,

```math
x_{j,0}+x_{j,2}+y_{j,0}+y_{j,2}=0,\qquad
     x_{j,1}+x_{j,3}+y_{j,1}+y_{j,3}=0.                                \tag{4}
```

For the P-equation all kernels are D-invariant on W, so it acts on the total of the eight counts. For the $Q'$-equation the vertex sign is $(-1)^n$ in both orientations. The only noninvariant kernel on W is $\nu_0=\chi_0\chi_1$ from (3). Its transforms are $\nu_0$ for n even and $\nu_1=\chi_1\chi_2$ for n odd, since $\chi_0\chi_1=\chi_2\chi_3$ on W and S fixes $\nu_0$. Once the total vanishes, the effective action on the alternating total therefore uses $(\nu_0+\nu_1)/2$ at these indices.

Both scalar operators are invertible. To see this take the unnormalized Fourier transform on U, keeping the m cyclic indices. For any fixed frequency we obtain an m-by-m system. At $e=0$ the entries are diagonal, with frequency in the H-coordinate possibly rescaled by $a^j$. When the last-bit frequency is trivial the diagonal entries for P are twice an odd integer and for $Q'$ equal to $-2$: sum the two d entries and use the distinguished point $(0,0)$. For nontrivial last-bit frequency they are $\pm4$ for each operator by the two isolated points. All off-diagonal entries are divisible by $8N$. Indeed at $e\ne0$ the scalar kernels are independent of the H-variable and are constant in W except for the averaged two characters, which are independent of d and hence have nonzero transform of size $8N$. Dividing each system by two or four as appropriate gives the identity modulo two. This first kills the total, then the alternating total, proving (4).

In particular no two translates of $\mathcal S$ agree up to sign. A pair relation would by (4) have to be a difference at the very same translation, cyclic index and vertex parity. Canceling the common group element, it would mean invariance under a nonidentity element of D. At $e=0,x=0,w=0$ its standard action would have to fix 1, leaving only S as a possibility. At $e=1,d=0$ that reflection does not fix $\mathrm i$.

## 3. The standard equation and its integer lifts

Suppress the translation and j indices temporarily. Put

```math
u=(x_0+y_0)+\mathrm i(x_1+y_1),\qquad
    v=(x_0+y_2)+\mathrm i(x_1+y_3).
```

Then $X=\sum_n\mathrm i^n x_n=u+v$, $Y=\sum_n\mathrm i^n y_n=u-v$ by (4). All pairs $u,v\in\mathbf Z[\mathrm i]$ lift integrally to (4). For the real parts $u',v'$, take

```math
(x_0,y_0,y_2,x_2)=(b',u'-b',v'-b',b'-u'-v')
```

and likewise on odd positions for the imaginary parts. By centering the four integers $0,u',v',u'+v'$ the least possible maximum absolute coordinate is $\lceil(|u'|+|v'|)/2\rceil$ for that pair. Changes of the free integer $b'$ are generated in width one.

Restore all indices. Define

```math
U_j(h,w)=u_j(h,w,0)+u_j(h,w,1),\qquad
 V_{j,d}=\sum_{h,w}v_j(h,w,d).
```

Let $v_{j,t}$ for $t=0,1,2,3$ denote respectively the four functions $\Re v_j,\Im v_j,-\Re v_j,-\Im v_j$. Set

```math
b_{j,t}=\sum_{h,w,d}\psi(a^{-j}h)\chi_t(w)
                   \bigl(v_{j,t}+v_{j,t-1}\bigr)(h,w,d).
```

The exact conditions on v and u are

```math
\begin{split}
   &V_{j,0}-V_{j,1}=\kappa\in\mathbf Z[\mathrm i]
                \quad\text{independent of }j,\\
   &U_k(x,w)=-\mathrm i(V_{k-1,0}-V_{k-2,0})\\
   &\hspace{33mm}
     -\frac{1+\mathrm i}{4}
      \sum_{j:\, k-j\in E}\sigma_{k-j}\psi(a^{-j}x)
                 \sum_{t=0}^3 \mathrm i^t\chi_t(w)b_{j,t}.
 \end{split}                                                        \tag{5}
```

There is no further condition on how $U_k$ is divided between the two d entries.

To check the formula, a rotation n on the vertices acts on the standard entry by multiplication by $\mathrm i^n$ and a reflection by conjugation. At $e=0$ the output is $2U_k$. At $e=1,2$ it is $2\mathrm i(V_{k-1,d}-V_{k-2,d})$. At (3) the coefficient on $\chi_t$, apart from the sign and H-character, is

```math
\frac{1+\mathrm i}2\,\mathrm i^t
           (x_t+x_{t-1}+y_{t+1}+y_{t+2})
       =\frac{1+\mathrm i}2\,\mathrm i^t(v_t+v_{t-1}) .
```

In fact the two reflected contributions come from $S\chi_0=\chi_{-1}$, $S\chi_1=\chi_{-2}$. Equating the outputs for the two last bits gives the first line of (5), since the two special indices are consecutive. The remaining equation gives the second line.

In particular the fraction in (5) never creates an integrality restriction. For one unit of real v at an input, absorb the shift in the W-characters, writing $c_t=\pm1,\ \prod c_t=1$. The relevant expression up to an overall sign is

```math
\frac{1+\mathrm i}{4}\bigl(c_0+c_2+\mathrm i(c_1+c_3)\bigr).
```

Both brackets vanish or both have absolute value two. The result is zero or a Gaussian unit. The imaginary input has the first bracket negated, with the same conclusion.

## 4. Realizing the decomposition group

We construct a Galois CM field K with group $G^+\times\langle c\rangle$, where c is complex conjugation. The imaginary unit belongs to K. On it rotations act trivially and the reflection S acts by conjugation. At one prime over p the decomposition group is trivial if p splits in the Gaussian field, and $\langle S\rangle$ otherwise.

Take a prime $\eta\equiv-1\bmod 8p$ away from p, put $M=\mathbf Q(\sqrt{-\eta})$ and $F=\mathbf Q(\sqrt\eta)$. The prime p splits in M; the local behavior in F is therefore the Gaussian one. In particular this includes $p=2$.

First construct a totally real dihedral field D' containing F, cyclic of degree four over F, such that the primes over p in F split in D'. Use the [ray class sequence and existence theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) (Milne, V.1.7 and Theorem 0.5). Take the product modulus of many primes split in $F(\mathrm i)$, including both primes of F over each chosen rational prime and avoiding $2p\eta$. On the ray class group kill $1+\tau$, where $\tau$ is the quadratic involution of F, and kill the classes of the primes over p. This quotient has a cyclic quotient of order four. Indeed on each pair of residue fields the ratio map kills $1+\tau$ and gives a cyclic factor of order divisible by four. The further loss costs only a bounded number of generators: the units, the chosen primes over p and the $1+\tau$ images of lifts of generators of the ordinary class group. More explicitly, in the kernel from the local term one may also have relations among these last lifts and the classes over p, but these are the image of a subgroup of a free integer group of that bounded rank. A product of arbitrarily many cyclic groups of order four cannot be reduced to exponent two by a bounded number of generators, by considering its subgroup of doubles. Thus such a quotient exists. It is acted on by inversion, so its kernel is stable. The field is totally real by using a finite modulus only. Inertia above $\eta$ maps isomorphically to the quadratic group since the relative extension is unramified there. Hence there is a lift of order two and the group is dihedral. When p is not split in F, the decomposition group over p has order two and maps onto the quadratic group, so we name its generator S. Otherwise choose any reflection.

Next realize $W\rtimes D$ over this dihedral field, keeping the designated decomposition group. The following elementary construction avoids any semisimplicity assertion in characteristic two. Choose a finite number of totally positive elements of D', each congruent to 1 at sufficiently high powers of every prime above p. For each choose a fresh completely split rational prime and prescribe valuation one at one of its primes and zero at all the others, also requiring zero valuations at the primes chosen for the other elements. Weak approximation gives these conditions. Their full sets of dihedral conjugates have independent square classes by these valuations. Adjoining all square roots gives, by [Kummer theory](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=75), a direct sum of regular binary modules as relative group, with a section of D permuting the roots. The section can be taken to contain the designated decomposition subgroup: choose the roots in the given p-adic embedding to be the unique square roots sufficiently close to 1. They are permuted accordingly by the decomposition action, including for p two by taking the congruences sufficiently deep. Every finite binary D-module, in particular W, is a quotient of finitely many regular modules. Taking the corresponding normal subfield gives the required semidirect product. All fields remain totally real.

Independently take a totally real extension with group $H\rtimes C_m$ and p completely split. Start from a real cyclic field of degree m with p split, taking prime conductor split in $\mathbf Q(\mu_{2m},p^{1/m})$. As in [the cubic construction](geometrically-simple-cubic-amplification.md), §2, the ray groups for many split primes give regular modules modulo two, up to a bounded loss from units, the ordinary class group's 2-rank, and the primes over p. Since m is odd this gives H as a quotient with the prescribed multiplier action; the extension splits since the m-th power of a lifted generator is invariant, and H has no nonzero invariants. Use a finite modulus so the extension is totally real. This group has no nontrivial 2-group quotient: its abelianization is cyclic of odd order. It thus gives a disjoint compositum with the preceding 2-extension.

Adjoin a fresh real quadratic field split at p for the last bit, for example of prime conductor $1\bmod8p$ away from all previous ramification. Finally adjoin M. The real field now has group $G^+$, and M supplies c. We have $\mathrm i\in FM$, giving the asserted action. The decomposition subgroup is as required, since all auxiliary independent fields split at p. The group has derived length at most three, by its displayed decomposition with abelian kernel U and metabelian quotient.

## 5. A principally polarized realization, including characteristic two

Write B for that decomposition subgroup. For the prime $\mathfrak P$ of K under consideration the prime in $K^B$ below it has completion $\mathbf Q_p$ and norm p. Take a positive power of the latter prime generated by $\gamma\in K^B$, say with norm $p^f$. We use that $K^B$ is CM since c is central and not in B. Form

```math
\beta=
    \prod_{\substack{gB\in G^+/B\\ \mathcal S(g)=1}}g\gamma
    \prod_{\substack{gB\in G^+/B\\ \mathcal S(g)=-1}}g\bar\gamma .
```

Right B-invariance makes this well-defined. At $\mathfrak P$ the extension of the chosen prime of $K^B$ has just one prime, of ramification index equal to that at p in K. Thus $\beta\bar\beta=p^f$ and its slopes on the indicated cosets are precisely $(1+\mathcal S(g))/2$. Here one uses the norm from $K^B$, not from K.

For any positive integer b set

```math
\alpha=\mathrm i\,\beta^b,\qquad Q=p^{fb}.
```

The translated sign patterns are all distinct even up to negation, so $\mathbf Q(\alpha^t)=K$ for every $t\ge1$. The [ordinary Honda–Tate criterion](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5) gives a geometrically simple ordinary class of dimension $|G^+|$: the slopes are all zero or one, the orbit has multiplicity one, and every positive power of Frobenius remains of full degree. Every geometric homomorphism of powers is defined over a finite extension and thus preserves the original first-cohomology eigenspaces, which have not merged. Faithfulness and Galois descent put it over the original base field.

We show how to choose b to obtain a principal polarization. This step avoids assuming ramification at a finite prime in $K/K^+$, which can fail in the situation at two. Put $z=\beta/\bar\beta$, an element with a nonzero finite valuation. There is an n such that z is **not** a $2^n$-th power in $K(\mu_{2^n})$. Otherwise take such roots $y_n$ in the cyclotomic tower over K. In its Galois group choose an element $\gamma_0$ acting on the tower of roots of unity by $1+2^a$, for a sufficiently large fixed $a\ge2$. It generates an open subgroup topologically, since the image of the cyclotomic action is open and $1+2^a$ generates $1+2^a\mathbf Z_2$ topologically. The ratio $\gamma_0 y_n/y_n$ is a root of unity of 2-power order. Multiplying $y_n$ by another such root of unity kills that ratio, by extracting a $2^a$-th root in the tower. The modified elements all lie in one finite field extension of K and their $2^n$-th powers are z times roots of unity. This contradicts the fixed nonzero valuation there.

Adjoin $y$ with $y^{2^n}=z$ over $K(\mu_{2^n})$. Some automorphism over that field acts by $y\mapsto\xi y$ with $\xi\ne1$. Complex conjugation sends y to $y^{-1}$ because $|z|=1$. Compose the two actions and extend to a normal closure. By [Chebotarev](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=173) choose an odd prime l away from p, and a prime in that closure with exactly this Frobenius. It restricts to c on K, and $l\equiv-1\bmod 2^n$. Reduction gives

```math
z^{(l+1)/2^n}=y^{l+1}\ne1,
                \qquad z^{l+1}=1
```

in the residue field, the nontrivial 2-power root of unity staying nontrivial. Thus the residue order of z is even. Choose b equal to half this order. Then $\alpha/\bar\alpha=-z^b\equiv1$ at the chosen prime. The prime below it in $K^+$ is inert in K and divides $\alpha-\bar\alpha$. By [Howe, Theorem (1.1)](https://arxiv.org/pdf/2001.05111#page=2) the class has a principally polarized representative. Fix this X.

## 6. The field of definition detects one parity

We use the [signed-count criterion](quadratic-extension-amplification.md), §1. Briefly, after extending coefficients a Tate wedge determines the differences between the counts at each oriented eigenvalue and its conjugate. The degree must be even and the normalized product raised to the t-th power must be one. These differences add under cups and are preserved by homomorphism pullback and by pushforward through duality, since top wedges are balanced. Conversely [Tate's homomorphism theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) and polynomial density of the integral homomorphisms allow arbitrary block placements of wedge factors in the linear span of pullbacks. Both signs of a count vector are available; one can pad by balanced pairs from the first power and project off extra complete top wedges. Thus $J_t$ is the least positive integer bounding the maximum absolute coordinate, called width, of generators of the signed lattice, since the root multiplicities here are one with no collisions.

Orient by $G^+$. Vanishing of the valuations means exactly the relations of §§2–3. The total count is zero by (4). For the product from $\beta$, at each coset $gB$ the exponents of $g\gamma$ and $g\bar\gamma$ are both half the total by the sign relation. Thus the untwisted normalized product is exactly one, for any b. In the twist, rotations have $\mathrm i$ and reflections $-\mathrm i$. Since the total is zero the remaining phase is minus one to the power of the total reflected count. Modulo two this count equals the sum of the real and imaginary parts of $Y=u-v$. The total of u is zero by (5), summing the first difference cyclically and the nonconstant characters over H. The total of v reduces modulo two to $m\kappa\equiv\kappa$. The exact additional condition is consequently

```math
t(\Re\kappa+\Im\kappa)\equiv0\bmod2 .            \tag{6}
```

We prove width-one generation when t is odd. First, changes in the free lifts in §3 are generated in width one; so are changes in the division of any $U_j$ between the d slots, by putting one unit in one slot and its negative in the other and taking $v=0$. It therefore suffices to generate the v-parameters with width-one lifts.

For $\kappa=0$ use real and imaginary generators separately. Within a row and one d slot take a difference of two point masses, or within a row use a point mass in each of the two d slots with the same sign. These generate precisely the constraint of equal masses in the two slots, independently at each row. Formula (5) has real and imaginary parts bounded by two for these generators: the two unit inputs contribute at most two in the frequency sum, and the special difference is supported in disjoint output rows. Divide each component between the d slots within bound one. The lift formula in §3 now gives width one.

The allowed values in (6) for odd t are generated additively by $2,2\mathrm i,1+\mathrm i$. For 2 put one real point mass at $(h,w)=(0,0)$ in the zero slot and its negative at the same point in the one slot, simultaneously in every row. There is no correction in (5). Likewise for $2\mathrm i$. For $1+\mathrm i$ use in the zero slot of every row a real point at $(0,0)$ and an imaginary one at $(0,w_*)$, where $w_*=(0,1,0,1)$. In the definition of $b_{j,t}$ the real input gives $(1,1,-1,-1)$; the imaginary one contributes its negative by the chosen signs. Again there is no correction. All these lifts have width one. This proves the odd case.

## 7. Lower and upper bounds for the other parity

If $\Re\kappa+\Im\kappa$ is odd, **every** $b_{j,t}$ is odd: modulo two the two consecutive coordinates of v used in its definition sum to this same parity, independently of t. Orthogonality in H and W applied to (5) gives

```math
\frac1{8N}\sum_{x,w}|U_k(x,w)|^2
       \ge\frac18\sum_{j:\,k-j\in E}\ \sum_{t=0}^3 b_{j,t}^2
       \ge \frac{|E|}{2}=\frac{T^2}{2}.
```

Indeed all $a^{-j}$ are distinct nonzero H frequencies, and the four W characters are distinct despite their product relation. If the physical coordinates have width M then both components of u are bounded by $2M$, and $|U_k|^2\le32M^2$. Hence $M\ge T/8$. Equality would force $|U_k(x,w)|^2=32M^2$ everywhere, in every row. Both components of u in both d slots would have absolute value $2M$ everywhere. By the lift formula in §3 both components of v would vanish everywhere, contradicting odd parity. Thus the lower bound is strict.

For the upper bound take in every row a real unit at $(h,w,d)=(0,0,0)$, so $\kappa=1$. Then $b_{j,t}=(1,1,-1,-1)_t$. At each w, (5) is zero or a fixed Gaussian unit times

```math
\sum_{e\in E}\sigma_e\psi(a^{e-k}x),
```

which has absolute value T by (2). At $w=0$ the unit is purely imaginary. Split $U_k$ equally between the d slots. Then both components of u are bounded by $T/2$, and the real component vanishes wherever v is supported. By the lift formula in §3 the physical width is at most $T/4$, since T is divisible by four. This lift and the generators of §6 generate the whole lattice for even t. Every such generating set needs an odd-parity member, so the lower bound applies. This proves (1). In particular the exact even-extension widths at s equal to 5 and 7 are respectively 1 and 2.

## Appendix. Numerical checks of the signal and the lifted width

The first loop compares the dihedral action with (5) on both unit inputs at every W argument, and checks cancellation using $w_*$. The second builds the binary fields using a primitive residue x with $x^s=b(x)$. It takes the high bit as the nonzero linear functional l, and the dot product with h to enumerate all additive characters in (2). The columns s, encoding of b, dimension, T and constructed upper width are $(5,5,126976,4,1)$, $(7,3,2080768,8,2)$, and $(9,17,33488896,16,4)$. This checks the combinatorial formulas only; the fields of definition for X are provided by the existence argument.

```js
const check=b=>{if(!b)throw Error("check failed");};
const parity=n=>{let p=0;for(;n;n&=n-1)p^=1;return p;};
const W=Array.from({length:16},(_,i)=>i).filter(i=>!parity(i));
const X=(w,t)=>1-2*((w>>(t&3))&1);
const rot=([a,b],n)=>[[a,b],[-b,a],[-a,-b],[b,-a]][n&3];
const delta=[0,1,2,3];
const plus=(u,v)=>[u[0]+v[0],u[1]+v[1]];
function pulse(w,v){
  // direct dihedral sum for x0=x1=0, u=0
  let out=[0,0];
  for(const t of delta) {
    const a=X(w,t), b=X(w,t+1);
    const c=X(w,t-1), d=X(w,t-2);
    const x=t<2?0:-v[t-2], y=t<2?0:v[t-2];
    out=plus(out,rot([x*(a-b)+y*(c-d), x*(a+b)-y*(c+d)],t));
  }
  const V=[...v,-v[0],-v[1]];
  let t=[0,0];
  for(const j of delta){
    const a=(V[j]+V[(j+3)%4])*X(w,j);
    t=plus(t,rot([a,a],j));
  }
  check(t[0]===out[0]&&t[1]===out[1]&&t.every(x=>x%4===0));
  return t.map(x=>x/4);
}
for(const w of W) {
  const q=pulse(w,[1,0]), r=pulse(w,[0,1]);
  check(q.every(x=>Math.abs(x)<=1));
  check(plus(q,pulse(w^10,[0,1])).every(x=>x===0));
}
for(const s of [5,7,9]){
  const N=1<<s, r=N-1, T=1<<((s-1)/2);
  let b,p;
  for(b=1;b<N;b+=2){
    p=[]; let x=1;
    do {p.push(x); x<<=1;if(x&N)x^=N|b;}while(x!==1);
    if(p.length===r)break;
  }
  check(p.length===r);
  // p[0..2]=1,2,4. Take the high bit for the affine slice.
  const E=p.map((x,i)=>[x,i]).filter(([x])=>x>=(N>>1));
  check(E.length===N/2 && E.every(([,i])=>i>=3));
  const sign=x=>1-2*parity(x&(x>>1)&0x55555555);
  let peak=0;
  for(let h=0;h<N;h++){
    let val=0;
    for(const [x] of E)val+=sign(x)*(1-2*parity(x&h));
    check(Math.abs(val)===T);
    for(const w of W){
      const [u,v]=pulse(w,[1,0]).map(c=>c*val/2);
      const lift=Math.ceil(Math.max(Math.abs(u)+Number(h===0&&w===0),Math.abs(v))/2);
      peak=Math.max(peak,lift);
    }
  }
  check(peak===T/4);
  console.log(s,b,128*N*r,T,peak);
}
```
