# A cubic jump with just two simple factors
## An exact source-power formula from a quadratic Gauss sum

> **导读**　扩域能让生成全部 Tate 类所需的源幂从 1 增到维数的平方根量级。这里仅用两个几何单因子，给出每个扩域次数上的精确公式。关键是把多个局部限制装进同一条 Galois 轨道，再用二次 Gauss 和达到整数下界。本文为研究稿，未经同行评议。

For an abelian variety over a finite field, how much harder can it become to generate its Tate classes after a base change? A [general result](quadratic-extension-amplification.md) bounds the amplification by a constant times the square root of the dimension. Known constructions in that note and its [odd-degree continuation](extension-degree-dichotomy.md) use an increasing number of simple factors. Here **two factors suffice**, and one can determine the answer over every extension.

Let $X/\mathbf F_Q$ be an abelian variety of characteristic p. Write $J_t$ for the least positive integer j such that rational $\ell$-adic **arithmetic** Tate classes on the first j self-powers, over $\mathbf F_{Q^t}$, generate those on every self-power over that field. Here $\ell\ne p$. Allow linear combinations, cup products and pullbacks and pushforwards by homomorphisms over the given field, with unrestricted intermediate powers. No arbitrary correspondences are supplied as inputs.

**Theorem.** Fix a prime $p\equiv1\bmod3$. For every odd $s\ge3$, put $N=3^s,\ r=(N-1)/2$. There is an ordinary principally polarized product of two geometrically simple, geometrically nonisogenous abelian varieties of dimensions N and $9r$, over a finite field of characteristic p, with

```math
g=\dim X=\frac{11N-9}{2},\qquad
   J_t=
   \begin{cases}
       1 &3\nmid t,\\
       1+3^{(s-3)/2} &3\mid t .
   \end{cases}                                                        \tag{1}
```

The Frobenius splitting field is metabelian. No two roots collide on taking any positive power. No new geometric homomorphisms between powers appear after extension. For fixed s, the construction also works over the prime field itself for a positive-density set of primes p.

The first three examples have dimensions $144,1332,12024$ and values $J_3=2,4,10$. The growth is of order $\sqrt g$ along this sequence. These statements concern generation within invariant cohomology; they do not address algebraicity of individual Tate classes.

## 1. The two orbits

Set $H=\mathbf F_N$, $U=H\oplus\mathbf F_3$, both written additively. Let a generate the subgroup of nonzero squares in H, of order r. The affine group used here is

```math
G^+=U\rtimes C_r,\qquad (h,d)\longmapsto (a^{-1}h,d)
```

for the indicated generator of the complement. The group acts on functions by inverse substitution. For $i\in\mathbf Z/r$, define linear forms on U by

```math
y_i(h)=\operatorname{Tr}_{H/\mathbf F_3}(a^i h),\qquad
     \xi_i(h,d)=d+\operatorname{Tr}_{H/\mathbf F_3}(a^i h/(a-1)).
```

Then $\xi_{i+1}=\xi_i+y_i$, and the generator of the complement shifts the indices forward. Since $-1$ is not a square in H, the $y_i$ represent all the lines in the dual of H exactly once. The $\xi_i$ give distinct lines outside it.

Take the two functions

```math
F(h,d)=1-2\mathbf1_{h=0},\qquad
   A_i(h,d)=1-2\mathbf1_{(y_i,\xi_i)\in S},\qquad
   S=\{(0,0),(1,0),(0,1)\}.
```

The first orbit consists of N translates of F. To understand the second orbit write $\zeta=\exp(2\pi\sqrt{-1}/3)$, $B=2+\zeta$, and use the Fourier convention

```math
\widehat A(\lambda)=|U|^{-1}\sum_{u\in U}A(u)\zeta^{\lambda(u)}.
```

The mean of $A_i$ is $1/3$. At frequencies $y_i,\xi_i,\xi_{i+1}$ the coefficients are, in order,

```math
-\frac29(B,\ B,\ -\zeta^2 B).
```

Indeed $1+2\zeta=-\zeta^2 B$. At $y_i-\xi_i$ the coefficient is zero. Include the complex conjugates at negative frequencies; all other nonconstant coefficients are zero. A translate indexed by $(u,v)\in\mathbf F_3^2$ replaces $(y_i,\xi_i)$ by $(y_i-u,\xi_i-v)$; this multiplies the three coefficients by $\zeta^u,\zeta^v,\zeta^{u+v}$.

Consequently the nine translates at each vertex i are distinct; the line $y_i$ distinguishes the vertices. Rotation makes these $9r$ translates one orbit. Its members are distinct from those of the first orbit. Both means are strictly positive, so none of the functions counted so far is the negative of another.

## 2. From signs to ordinary abelian varieties

We give the realization to keep track of the root of unity, which is essential here. First take a totally real cyclic field E of degree r in which p splits completely. For example choose an auxiliary prime $\lambda$ splitting completely in $\mathbf Q(\mu_{2r},p^{1/r})$ and take the degree-r subfield of $\mathbf Q(\mu_\lambda)$. The Frobenius p is an r-th power modulo $\lambda$, as required.

There is a totally real Galois field R with group $G^+$, fixed field E under U, and complete splitting at p. Here are details of the [ray class argument](extension-degree-dichotomy.md) in this case. Take many auxiliary primes splitting completely in $E(\zeta)$, avoiding p and 3. For the modulus given by the product of all their prime factors in E, the [ray class sequence and existence theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) (Milne, V.1.7 and Theorem 0.5) give, modulo cubes, one regular $\mathbf F_3[C_r]$-module from the local term for each rational prime. The dimension loss is bounded independently of their number: one first divides by the image of the units, then allows the 3-rank of the ordinary class group for the Tor term, and finally kills the classes of the primes above p. Since $3\nmid r$, semisimplicity gives the prescribed quotient module U for sufficiently many primes. The equivariance of Artin symbols makes the field normal with this conjugation action. If a lift of the generator has r-th power w, then w is fixed in U; multiplying the lift by the translation $-w/r$ splits the group. The Galois extension has odd degree, so is totally real.

Put $K=R(\zeta)$, with group $G^+\times\langle c\rangle$ where c is complex conjugation. Our congruence on p makes it split completely also in K. Choose a prime $\mathfrak P$ over p and $f>0$ with $\mathfrak P^f=(\gamma)$; then $N_{K/\mathbf Q}(\gamma)=Q=p^f$. For a sign function A on U set

```math
\alpha(A)=
    \prod_{\substack{b\in G^+\\A(b\cdot0)=1}}b\gamma
    \prod_{\substack{b\in G^+\\A(b\cdot0)=-1}}b\bar\gamma .
```

This is a Weil Q-number: it is integral and its product with its conjugate is Q. At $b\mathfrak P$ its slope is $(1+A(b\cdot0))/2$. The group $G^+$ acts on the signs by inverse substitution; c negates them. Use the two Weil numbers

```math
\alpha(F),\qquad \zeta\alpha(A_0).
```

Thus **every** oriented member of the second orbit acquires the same factor $\zeta$, and none in the first does. The sign orbits just computed distinguish all roots, even after raising them to any common positive power. In particular the action on the roots factors through a metabelian group. In fact it is faithful: the first orbit detects translations in H and the multiplier, and the second detects the remaining translation; c changes the sign of the mean.

By the [ordinary Honda–Tate criterion](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5), each orbit together with its conjugate occurs with multiplicity one on an ordinary simple factor: exactly half of its roots are p-adic units. Since every positive power still gives a full orbit, the factors stay simple and nonisogenous over every finite extension, hence geometrically. Both dimensions are odd, so [Howe, Theorem (1.2)](https://arxiv.org/pdf/2001.05111#page=2) gives principally polarized representatives over the same base field. Their product is X. Any geometric homomorphism of powers is defined over some finite extension. The label spaces still have distinct eigenvalues there, so that such a map commutes already with the original Frobenius on first cohomology. By faithfulness and Galois descent, it is defined over the original field.

For the assertion about prime fields first construct K with one admissible p, then keep K fixed. Every rational prime splitting completely in the normal closure of the Hilbert class field of K splits in K with principal primes. This positive-density set permits $f=1$.

## 3. The exact lattice

We recall the [signed-count criterion](quadratic-extension-amplification.md), §1. In the present case there is one coordinate per oriented root, the difference of the counts at it and its conjugate. Form the lattice of integral vectors with even total and product of normalized eigenvalues $\alpha/\sqrt Q$, raised to the indicated counts and then to the t-th power, equal to one. Then $J_t$ is the least positive integer bounding the maximum absolute coordinate of a set of integral generators.

Indeed, after extending coefficients to split Frobenius, a Tate wedge has exactly this constraint. Pullbacks preserve differences, cups add them, and projection off a top wedge removes only balanced pairs; for general pushforward use duality. Conversely [Tate's homomorphism theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) supplies all block maps on first cohomology after linear extension. Integral homomorphisms are Zariski dense in their span, so exterior pullbacks by these block maps are available in the linear span of actual pullbacks. Both signs of each bounded generator can be realized on the corresponding power, since all multiplicities are one. Place them disjointly on a larger power and add balanced pairs from the first power until the counts match the desired wedge plus top wedges on the extra factors. Project off those factors. Linear-span equality descends to the original coefficient field.

For the roots of §2 the valuation condition is precisely that the linear combination of the sign functions is zero. This already implies an even total, by reducing at one input modulo two. Moreover it gives **no residual phase from the untwisted roots**: in the unnormalized product the exponents of $b\gamma$ and $b\bar\gamma$ are both half the total count for each b. Their product over b therefore cancels the power of $\sqrt Q$ exactly.

Write $z_h$ for the first-orbit coordinates, indexed by the shift in H, and $Z=\sum_h z_h$. Encode the second-orbit coordinates as

```math
T_i(X,Y)=\sum_{u,v=0}^2 t_{i,u,v}X^uY^v
       \quad\text{in }\mathbf Z[X,Y]/(X^3-1,Y^3-1).
```

Use $s_i,a_i,b_i,c_i$ for its values at $(1,1),(\zeta,1),(1,\zeta),(\zeta,\zeta)$. At $\xi_{i+1}$ and at zero the equations are

```math
b_{i+1}=\zeta^2 c_i,\qquad
   \frac{N-2}{N}Z+\frac13\sum_i s_i=0 .                                  \tag{2}
```

Thus $k=\sum_i s_i/(N-2)$ is integral, since $\gcd(N/3,N-2)=1$, and $Z=-Nk/3$. The first-orbit contribution at h is $Z-2z_h$; using the remaining Fourier coefficients gives exactly

```math
z_h=-\frac k3-\frac19\sum_i
              \operatorname{Tr}_{\mathbf Q(\zeta)/\mathbf Q}
                    (B a_i\zeta^{-y_i(h)}).                             \tag{3}
```

Conversely (2) and (3), with integral entries, suffice for the valuation condition.

Put $\pi=1-\zeta$, $\mathcal O=\mathbf Z[\zeta]$. At each vertex the four evaluations agree modulo $\pi$, and the first equation in (2) propagates this residue around the cycle. Call the common residue $\mu\in\mathbf F_3$. Since $r\equiv N-2\equiv1\bmod3$, we have

```math
\sum_i s_i\equiv k\equiv\mu\bmod3 .
```

The only phase left is the chosen twist $\zeta^{t\sum_i s_i}$. Thus the exact relation condition adds precisely $t\mu=0$.

## 4. Everything of residue zero is generated in width one

This step is integral. A large vector of nonzero residue would not prove amplification if comparable widths were already required in the kernel.

First, for $v\in\mathbf F_3$ put $D_v=Y^v(1+XY+X^2Y^2)$. These three diagonals have disjoint support, contribute three to the constant evaluation and zero to all three active nonconstant evaluations. For $k=3$ place two distinct diagonals at every vertex except one, where we use only one. The total is $6r-3=3(N-2)$, and $z_h=-1$ everywhere. Subtract multiples of this relation to achieve $k=0$. Now each $s_i$ is divisible by three and their sum is zero. Opposite diagonals at separate vertices reduce them all to zero, still using only generators of width one.

Next, $a_i,b_i,c_i$ lie in $\pi\mathcal O$, and the mixed difference

```math
c_i-a_i-b_i+s_i\in\pi^2\mathcal O=3\mathcal O
```

follows term by term. Let $a_i^*,b_i^*,c_i^*$ denote the values after division by $\pi$ and reduction modulo $\pi$. With $s_i=0$ we have $b_{i+1}^*=b_i^*+a_i^*$, so that $\sum_i a_i^*=0$. Use the generator

```math
T_i=Y(1-X),\qquad T_{i+1}=X-Y
```

with other vertices zero. Its two triples are $(\pi,0,\zeta\pi)$ and $(-\pi,\pi,0)$, satisfying (2). Since $B\pi=3$, (3) is a difference of traces of cube roots divided by three, hence belongs to $\{0,1,-1\}$. Adjacent differences generate the entire zero-sum space of the $a_i^*$. After clearing these the $b_i^*$ are constant; clear that constant using $T_i=X(1-Y)$ simultaneously at every vertex. Its triple is $(0,\pi,\zeta\pi)$, and the central coordinates are zero.

Now the three evaluations are in $3\mathcal O$. The polynomials

```math
P_a=(1-X)(1-XY^{-1}),\quad
 P_b=(1-Y)(1-YX^{-1}),\quad
 P_c=(1-X)(1-Y)
```

each give $\pi^2$ at the named evaluation and zero at the other three, counting the constant one. All have width one in the group ring. At a single vertex $X^jP_a$, $j=0,1$, generates the possible a-values. The first-orbit entries still have absolute value at most one since $\pi^2=-3\zeta$ and $\operatorname{Tr}(B\zeta^u)\in\{0,3,-3\}$. Pair $X^jP_c$ at i with $Y^{j+2}P_b$ at $i+1$ to generate all c-values and their matching b-values; this needs no first-orbit entries.

What remains at each vertex has all four evaluations zero. By Fourier inversion its coefficients depend only on $u-v$, with the three resulting values summing to zero. Differences of diagonals generate precisely these arrays. This proves the assertion, so $J_t=1$ if $3\nmid t$.

## 5. The cost of the remaining residue

Suppose $\mu\ne0$. All $a_i$ are nonzero Eisenstein integers, so their squared absolute values are at least one. Also $k\ne0$. Distinct frequencies in (3) and $|B|^2=3$ give

```math
\frac1N\sum_h z_h^2
       =\frac{k^2}{9}+\frac{2}{27}\sum_i|a_i|^2
       \ge\frac{N+2}{27} > \left(3^{(s-3)/2}\right)^2 .                 \tag{4}
```

Integrality forces width at least $1+3^{(s-3)/2}$. We show this is attained.

Set $q_0=1,\ q_i=2$ for the other vertices, $d_0=0$, and $d_{i+1}=d_i+q_i+2$ modulo three. This closes up because $4r-1$ is divisible by three. Take $T_i=X^{q_i}Y^{d_i}$, which satisfies the edge equation. At $(N-3)/6$ distinct vertices add one diagonal avoiding the existing monomial. This is possible since each point lies on just one of three diagonals. The new total is $r+(N-3)/2=N-2$, so $k=1$; all these entries have width one.

It remains to control (3). First use $a_i=\zeta^2$ for *all* i in the nonconstant sum. The product $B\zeta^2=-\sqrt{-1}\sqrt3$ is purely imaginary. Since $-1$ exchanges squares and nonsquares, the resulting nonconstant expression is

```math
\frac{\sqrt{-1}\sqrt3}{9}
     \sum_{x\in H^\times}\chi(x)\zeta^{-\operatorname{Tr}_{H/\mathbf F_3}(xh)}
```

where $\chi$ is the quadratic character. It vanishes at zero and elsewhere is real of absolute value $\sqrt{3N}/9=3^{(s-3)/2}$. Indeed the squared absolute value of the character sum for nonzero h is N: substituting $x=uy$ in the double sum gives the term $N-1$ at $u=1$ and $-\chi(u)$ at every other nonzero u.

Finally $B(\zeta-\zeta^2)=3\zeta$, so changing the entry at vertex zero and restoring the constant term adds

```math
-\frac{1+\operatorname{Tr}_{\mathbf Q(\zeta)/\mathbf Q}
                           (\zeta^{1-y_0(h)})}{3}
                     \in\{0,-1\}.
```

Thus all first-orbit coordinates are integral and within the claimed bound. The new vector has residue one and, together with the kernel of §4, generates the full valuation lattice. For $3\mid t$, every generating set must include a vector of nonzero residue. This proves (1).

## Appendix. A direct finite check

The JavaScript below checks the lift against the original translated signs at all $3N$ inputs, without using the character-sum estimate. It finds a primitive residue x with $x^s=c(x)$ by searching the base-three coefficient lists c. A full cycle on nonzero elements proves the quotient ring is a field. The nonzero linear functional extracting the constant coefficient can replace the trace throughout: it is the trace multiplied in the argument by a fixed nonzero scalar. For each h the initial $\xi_0$ runs through all three values, so its h-dependent offset need not be computed. A diagonal contributes the constant one to the sign sum.

The columns are s, the encoding of c, dimension, Z, $\sum_h z_h^2$, and width. They give respectively $(3,5,144,-9,29,2)$, $(5,5,1332,-81,2205,4)$, and $(7,11,12024,-729,177309,10)$.

```js
for (const s of [3,5,7]) {
  const N=3**s, r=(N-1)/2, M=N/3;
  const assert=b=>{if(!b)throw Error("failed");};
  // x^s=c(x); find a relation for which x has order N-1.
  let c, y;
  for(c=1;c<N;c++){
    const seen=new Set(); y=[];
    let h=1;
    while(h&&!seen.has(h)){
      seen.add(h); y.push(h%3);
      const d=Math.floor(h/M);
      h=h%M*3;
      for(let j=1;j<N;j*=3)
        h+=((Math.floor(h/j)+d*Math.floor(c/j))%3-
             Math.floor(h/j)%3)*j;
    }
    if(seen.size===N-1)break;
  }
  assert(c<N);
  const q=[1,...Array(r-1).fill(2)], b=[0];
  for (let i=0;i<r;i++) b.push((b[i]+q[i]+2)%3);
  assert(b[r]===0);
  let Z=0, width=0, E=0;
  for(let h=0;h<N;h++){
    let numer=-1, xi=0, vals=Array(3).fill((N-3)/6);
    for(let i=0;i<r;i++){
      const a=h===N-1 ? 0 : y[(h+2*i)%(N-1)];
      numer-=[1,-1,0][(q[i]+3-a)%3];
      for(let d=0;d<3;d++){
        const u=(a+3-q[i])%3, v=(xi+3+d-b[i])%3;
        vals[d]+=u+v<=1 ? -1:1;
      }
      xi=(xi+a)%3;
    }
    assert(numer%3===0 && xi===0);
    const z=numer/3;
    assert(vals.every(v=>v===N/3+2*z));
    Z+=z; width=Math.max(width,Math.abs(z)); E+=z*z;
  }
  assert(Z===-M && E===N*(N+2)/27 && width===1+3**((s-3)/2));
  console.log(s,c,N+9*r,Z,E,width);
}
```
