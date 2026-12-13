# Prescribing a complete extension profile on one geometrically simple variety
## Exact independent heights for every prime-power step

> **导读**　同一有限域、同一个有理自同态域上，一次幂就够的几何单簇，扩域后所需的源幂可以在二次调成 17、四次调成 29、八次调成 37、三次和六次调成 44。这里给出所有扩域次数的精确公式，实现固定周期内服从最小公倍数律的全部单调取值表，范围达到维数平方根量级。本文为研究稿，未经同行评议。

How many copies of an abelian variety are needed as sources for the arithmetic Tate classes on all its powers? Can the answer be 1 over the base field, 17 over the quadratic extension, 29 over the quartic, 37 over the octic, and 44 over the cubic and sextic? **Yes.** These five values can even be prescribed as part of a rule giving the answer at every extension degree.

For a positive-dimensional abelian variety $X/\mathbf F_Q$, write $J_t$ for the least positive j such that over $\mathbf F_{Q^t}$ the arithmetic Tate classes on $X,\ldots,X^j$ generate those on all powers. We use rational $\ell$-adic cohomology ($\ell\nmid Q$), linear combinations, cup products and pullbacks and pushforwards by homomorphisms over that same field, with no restriction on intermediate powers. Arbitrary correspondence inputs are not allowed.

**Theorem (exact profiles).** Fix $n>1$. There are positive constants $c_n$ and a positive-natural-density set of dimensions g such that the following holds for every prime p. For every such g there are a finite field of characteristic p and a Galois CM field K of degree $2g$ simultaneously supporting **all** the following settings. Independently choose integers

```math
1\le j_{r,k}\le c_n\sqrt g
          \qquad(r\text{ prime},\ 1\le k\le v_r(n)).
```

There is an ordinary principally polarized geometrically simple X of dimension g over that field with

```math
\operatorname{End}^0(X)=\operatorname{End}^0(X_{\rm geom})=K,
   \qquad
   J_t(X)=\max\big(\{1\}\cup
             \{j_{r,k}:r^k\mid\gcd(t,n)\}\big)\qquad(t\ge1).           \tag{1}
```

The normalized phases of valuation-zero relations have exact exponent n. No positive power merges Frobenius roots, and geometric endomorphisms are already defined over the base. For each g in this set the simultaneous assertion also holds over a positive-density set of **prime fields**, now varying p. No claim of dimensions coprime to n is made.

Take $n=24$ to get the opening example. The effect of a smaller entry following a larger entry on a single prime chain is simply to leave the previous maximum intact. In particular this realizes *all* divisibility-nondecreasing profiles depending only on $\gcd(t,n)$, starting at 1, lying in the displayed range, and obeying the universal least-common-multiple law

```math
J_{\operatorname{lcm}(a,b)}\le\max(J_a,J_b).
```

Indeed monotonicity forces equality there, and each divisor is the least common multiple of its prime-power parts. The law for arbitrary X is proved in [Prime-power triggers](prime-power-triggers.md), §1, henceforth **Triggers**. We do not assume that all X satisfy monotonicity. The order of the interval in (1) is optimal by the [general square-root bound](quadratic-extension-amplification.md), §§1–2.

For a fixed n, even without monotonicity the possible sizes on its divisors are described up to constants by the same maxima, when $J_1=1$. In fact for $t\mid n$ the maximum of $1,J_{r^k}$ over $r^k\mid t$ is between $J_t$ and $2nJ_t$, by both inequalities of Triggers §1. One may clip these entries at $\lfloor c_n\sqrt g\rfloor$ at a further bounded factor by the square-root bound. Formula (1) improves this comparison to equality for the monotone profiles in its range.

**Proof idea.** A single residue controls every prime and level. Each level reads it through its own modulus. The hard part is that a single generator may have to meet the cost of several levels at once, even for powers of one prime. We give the measurements different **output tags**: the large entries then use different cells, so the cost is the maximum, not their sum. The input residue is held constant only *after* summing the tags. Holding it constant at every tag would already make the base-field kernel expensive.

## 1. Ingredients and parameters

Use the notation

```math
R=2\,\operatorname{rad}(n),\qquad d_0=Rn,\qquad d=d_0^2,\qquad
   A=\mathbf Z/d,\quad\Delta=A^\times .
```

Number the pairs $(r,k)$ of (1) by $i=1,\ldots,q$, and write $j_i=j_{r,k}$. Fix distinct nonzero tags $i\in C_L=\mathbf Z/L$, where $L=2(q+1)$. Define

```math
e_i=r^{v_r(n)-k+1+v_r(R)},\qquad s_i=d/e_i.
```

Each $e_i$ divides $d_0$, so $s_i$ is a multiple of $d_0$, in particular $s_i^2=0\bmod d$. Also $4\mid d$; $e_i\ge3$, and $R\mid d_0$. Our extra factor R will make the large table entries uniform over the unit group.

There are q measurement directions and u spare directions. The number u will be a sufficiently large **constant depending only on n**, with $l=q+u$ odd. Set

```math
N=4+l,\qquad C=\varphi(d)d^{N-1},\qquad
                        g=d C L m ,                                    \tag{2}
```

where m is sufficiently large and coprime to $dl$. These dimensions have positive natural density. The capital C is the number of entries contributing to a fixed measurement coordinate at one tag and one cyclic time.

**Disjoint signs.** On $C_m$ we require q polynomials $D_i$ with coefficients in $\{0,1,-1\}$, disjoint supports avoiding $0,\ldots,l+8$, and

```math
D_i(1)=H_i=Cj_i,\qquad
  \min_{\rho^m=1,\ \rho\ne1}|D_i(\rho)|\ge \sqrt{L e_i}\,H_i .          \tag{3}
```

Here and below negative powers of the cyclic variable Z are read modulo m. We prove existence for all sufficiently large m after decreasing $c_n>0$.

Split the available interval into q intervals of lengths comparable to m. In each put a shifted flat Littlewood polynomial from [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://annals.math.princeton.edu/2020/192-3/p06); its modulus on the entire unit circle lies between $c\sqrt m$ and $C'\sqrt m$ with constants depending on q. Let its sum be $h_i$. Initially require only $H_i\le\sqrt m$.

Independently at each available position erase its letter with probability $\varepsilon=m^{-1/4}$. At an erased position put a single letter of colour i and sign $\operatorname{sgn}(H_i-(1-\varepsilon)h_i)$, with **unconditional** probability

```math
\frac{|H_i-(1-\varepsilon)h_i|}{m-l-9}.
```

These probabilities sum to $O(m^{-1/2})<\varepsilon$; leave the other erased positions blank. The expected sum of each colour is exactly $H_i$. At a nontrivial m-th root the expected change is $O(\varepsilon\sqrt m+m^{-1/2})$, since the complete sum on the available positions has modulus at most $l+9$. For each colour, frequency and real or imaginary part the sum of variances is $O(m\varepsilon)$, and centered summands are bounded by four. The probability of a deviation above $m^{9/20}$ is at most $2\exp(-c' m^{3/20})$: for $|t|\le1/4$ expand the exponential of a centered summand Y to bound its expectation by $\exp(2t^2\mathbf E Y^2)$, then take $t$ a small constant times $m^{9/20}/(m\varepsilon)$ with either sign. This bound also applies to the number of blanks. By a union bound one outcome has all deviations within this tolerance and $\gg m^{3/4}$ blanks. Fill at most $q m^{9/20}$ of them with the appropriate signs to make all sums exact. The nontrivial Fourier values retain modulus at least $c\sqrt m/2$, which gives (3) in the stated range by (2).

## 2. Arithmetic realization and the table

We use the arithmetic construction of [An entire interval over one endomorphism field](full-interval-on-one-endomorphism-field.md), §§2–3, with the parameter extensions in Triggers §2. Here the group of oriented labels and the vertex set are

```math
G^+=(A^N\rtimes\Delta)\times C_L\times C_m,\qquad
                         G^+/\Delta=A^N\times C_L\times C_m .
```

The multiplier b acts by simultaneous multiplication on every A coordinate, and does not act on the tag or time. Write a vertex as

```math
(v,X,Y,G,X_1,\ldots,X_l;\ w,k).
```

A label has translation coordinates $(c,h_X,h_Y,h_G,h_1,\ldots,h_l)$, multiplier b, tag $\tau$ and time j. Its inverse action subtracts the translation and divides by b on the first N coordinates; the last two inputs become $w-\tau,k-j$.

A sign table $\mathcal S$ on these vertices with left translates distinct even up to sign gives an X for which $J_t$ is the least positive integer bounding the width $\max_u|z_u|$ of generators (that is, the maximum absolute coordinate of each generator) of the lattice

```math
\sum_{u\in G^+} z_u\mathcal S(u^{-1}\cdot)=0,\qquad
                  t\sum_{u\in G^+} b(u)z_u=0\bmod d_0 .               \tag{4}
```

Here $z=(z_u)\in\mathbf Z^{G^+}$, and the first equation already forces even total. We spell out why the changes of parameters are permitted.

* Take a split-at-p imaginary quadratic field disjoint from the d-th roots of unity, then take N independent Kummer generators $y_i^d$ of norm one as in the cited construction. Valuation one at separate split primes and sufficiently deep congruences to 1 above p give the full translation group and allow the chosen roots in $\mathbf Q_p$. The full d-th roots of unity supply $\Delta$; conjugation is a separate central factor of order two. Adjoin real cyclic fields of degrees L and m at **separate** fresh prime conductors splitting p as in that construction. The resulting CM field K has group $G^+\times\langle\iota\rangle$, with a decomposition group over p contained in $\Delta$.
* The Weil numbers used there are $\theta\beta^a$, with $\beta$ the product of a prime-power generator or its conjugate according to the sign table. Here take $\theta$ a primitive **$d_0$-th**, not d-th, root in K. The unnormalized valuation equalities in the first equation of (4) cancel the untwisted factors after normalization, leaving just the indicated phase. A common exponent a works for the finite list of settings: in the polarization argument of the cited §3 use the tower for $\operatorname{ord}(\theta^2)=d_0/2$; the common identity sign gives the required common nonzero valuation, also at $p=2$. The inert-prime criterion of [Howe, Theorem (1.1)](https://arxiv.org/pdf/2001.05111#page=2) supplies principal polarizations. For prime fields use that section's simultaneous ray-class choice at one inert prime instead.
* Distinct signed translates give full degree under every positive power. The [ordinary Honda–Tate criterion](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5), [Tate's theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) and the [signed-count criterion](quadratic-extension-amplification.md), §1, apply exactly as there. In particular these are assertions about the classes and operations specified above, not assertions that every Tate class is algebraic.

**The rows.** Write $[f]$ for the list negative at $v=f$, positive elsewhere, independent of w. Write $[f]_e$ for the same rule using $v\equiv f\bmod e$. A semicolon followed by a tag means that the negative exception is subject to the additional condition that w equals that tag. Thus $[f;0]$ always has just one exceptional pair $(v,w)$. A minus sign on the outside reverses **all** signs of a row.

Use the following rows in order:

```math
\begin{array}{c|l}
    k & \mathcal S\\ \hline
    i-1,\quad 1\le i\le l & [X_i;0]\\
    l,l+1,l+2 & [0], [1], -[1]\ \text{respectively}\\
    l+3,l+4,l+5,l+6 & [X], [Y], [X+Y], [X+G]\ \text{respectively}\\
    l+7,l+8 & [G], [G+1]_R\ \text{respectively}\\
    [Z^k]D_i\ne0 & ([Z^k]D_i)\,[X_i+1;i]_{e_i}\\
    \text{remaining} & +1 .
\end{array}                                                           \tag{5}
```

By (3) the assignments are disjoint. The identity sign is always negative.

## 3. Separating the equations

At each $j,\tau$, the entries of z can be indexed independently by

```math
b\in\Delta,\qquad c,x,y,g',a_1,\ldots,a_l\in A,
```

where $x=c-h_X,\ y=c-h_Y,\ g'=c-h_G,\ a_i=c-h_i$. The symbol $g'$ here denotes a coordinate, not a dimension. The margin of a function f of these indices is the vector $\sum T^f z$ in $\mathbf Z[A]=\mathbf Z[T]/(T^d-1)$; unless otherwise indicated take the sum at each time and tag separately.

First, the valuation equation of (4) forces

```math
\sum_{c,x,y,g',a_1,\ldots,a_l,b} z=0
                             \qquad\text{at every } j,\tau .            \tag{6}
```

Indeed sum the table over v; this leaves only a table on time and tag. It is independent of all other input coordinates. Its transform at roots $\rho^m=\zeta^L=1$ is nonzero: divide by two and reduce at any prime over two. The all-positive baselines vanish since $4\mid d$; the tag-independent exceptions vanish since L is even, and the long rows vanish since $s_i$ is even. Only $1+\rho+\cdots+\rho^{l-1}$ remains. This is nonzero since l is odd and coprime to m, including when the reduced root is one. Cyclic inversion proves (6). Two translates accordingly cannot be opposites and can agree only at the same time and tag. Then rows $l,l+1$ recover c and $c+b$; the singleton rows recover all translation coordinates. This verifies the required distinctness.

Put $I=(T-1)$, the augmentation ideal. By (6) all margins lie in I. For $e\mid d$, let $P_e$ multiply by $\sum_{a=0}^{d/e-1}T^{ae}$: sum the coefficients in each residue modulo e and repeat that sum on all lifts. Define the following margins:

```math
\begin{array}{c|c|l}
   \text{notation}&\text{function}&\text{indices retained}\\ \hline
   U_i,\ V_i & a_i,\ a_i+b & j,\tau\quad(1\le i\le q)\\
   U_i & a_i & j,\tau\quad(q<i\le l)\\
   B & b & j,\tau\\
   U_0,\ S & c,\ c+b & j\ \text{only: sum over tags}\\
   U_G,\ V_G & g',\ g'+b & j\ \text{only: sum over tags}.
\end{array}
```

The first equation of (4) is equivalent to (6) together with these constraints:

```math
\begin{aligned}
 U_{0,j}+S_{j-1}-S_{j-2}&=0, \\
 \text{the tag-summed margins of }x,\ y,\ x+y-c,\ x+g'-c
                      &\text{ all vanish at each }j,\\
 U_{G,j}+P_R V_{G,j-1}&=0,\\
 U_{i,\tau}&=-F_i*P_{e_i}V_{i,\tau-i}
                    &&(1\le i\le q),\\
 U_{i,\tau}&=0 &&(q<i\le l).
\end{aligned}                                                          \tag{7}
```

Here $F_i=Z^{-(i-1)}D_i$ and a star denotes cyclic convolution in time. For example, the translated long exception is $v\equiv X_i+a_i+b\bmod e_i,\ w=\tau+i$; its time shift is measured from the singleton row $i-1$. Every baseline cancels by (6). For each nontrivial v-character, the slopes $0,X,Y,X+Y,X+G,G,X_i$ give distinct characters in the vertex variables, because the coefficient vectors of any two differ by a unit in some coordinate. This separates all the equations in (7). The trivial v-character contributes nothing further by augmentation.

### The common residue

On I write

```math
\lambda(V)=\sum_a a V_a\bmod d,\qquad
                      \mathcal L(V)=\sum_{a\ {\rm even}} V_a\in\mathbf Z.
```

Each unit b is odd, so the margins of u and $u+b$ for any coordinate u have opposite $\mathcal L$. For even e we have $\mathcal L(P_e V)=(d/e)\mathcal L(V)$, and for odd e this is zero. Therefore

```math
\mathcal L(U_i)=\mathcal L(V_i)=
         \mathcal L(U_G)=\mathcal L(V_G)=
                       \mathcal L(U_0)=\mathcal L(S)=0                 \tag{8}
```

for all the paired margins. For the measurements and the G equation, an integer sequence equal to an integral linear operator applied to itself times a scalar $s>1$ is zero by repeated divisibility. For S the recurrence has characteristic polynomial $X^2-X+1$, whose roots have order six, whereas m is odd.

Write $\delta_{\tau,j}=\lambda(B_{\tau,j})$. Equivalently this is $\lambda(V_i)-\lambda(U_i)$ at each measured direction, hence it is even by (8). The four vanishing margins in (7) imply $\lambda(U_0)=\lambda(U_G)=0$ by taking first moments. It follows that

```math
\sum_\tau\delta_{\tau,j}=\lambda(S_j)=\lambda(V_{G,j})
                               =\delta\quad\text{independent of }j,
                   \qquad R\mid\delta .                               \tag{9}
```

In fact the first line of (7) gives constancy, and its G line gives $(d/R)\delta=0\bmod d$ since $\lambda(P_e V)=(d/e)\lambda(V)$. For each i,

```math
\lambda(V_{i,\tau,j})\equiv\delta_{\tau,j}\pmod {e_i},
                                                                         \tag{10}
```

since $\lambda(U_i)$ is a multiple of $s_i$ and $e_i\mid s_i$. Thus every measurement sees the **same** residue after summing tags, without imposing constancy at each tag.

The second condition of (4) is $tm\delta=0\bmod d_0$. As m is prime to d and $R\mid\delta$, the allowed residues are exactly the multiples in A of

```math
a=\frac{Rn}{\gcd(n,t)} .                          \tag{11}
```

Their realization is proved below. For the pair $(r,k)$ corresponding to i we have

```math
e_i\nmid a\quad\Longleftrightarrow\quad r^k\mid t.
                                                                         \tag{12}
```

## 4. The kernel of the residue costs just one copy

We prove that a fixed choice of u, depending only on n, makes the solutions of (6)–(7) with $\delta=0\bmod d$ generated in width one, uniformly in the signs, m and the chosen heights. The proof first produces bounded integral generators *without* the spare directions. These directions then convert the bound to one. This order of choices avoids any dependence of the number of spare directions on the desired heights.

### Integral lifts in a single time slice

Forget the spare coordinates by summing over them. Within one time, the measurements $U_i,V_i$, the b margin B, and the two tag-summed pairs $U_0,S$ and $U_G,V_G$ can be prescribed simultaneously subject only to these conditions:

* The margins have total zero and B is supported on units.
* Each pair U,V has $\mathcal L(V)=-\mathcal L(U)$ and $\lambda(V)-\lambda(U)=\lambda(B)$, using $\sum_\tau B_\tau$ for a tag-summed pair.
* To make the four additional margins of (7) vanish require $\lambda(U_0)=\lambda(U_G)=0$.

These are necessary. To see sufficiency, first consider just u and $u+b$ with fixed B. Put B in the cells with $u=0$, then put the required U along $b=1$; the latter leaves B unchanged because U has sum zero. The remaining correction to V has both $\mathcal L$ and $\lambda$ zero. Such corrections form exactly

```math
I_{00}=(T^2-1)I .
```

Indeed zero total separately on each parity gives a representation $(T^2-1)w$. The moment condition says $2\,\operatorname{aug}(w)=0\bmod d$. Subtract an integral multiple of the sum of all even monomials, which is killed by $T^2-1$, to give w augmentation zero. Now $(T^{-1}-T)I=(T^2-1)I$ is supplied by opposite rows along $b=-1,1$ with zero change of U or B.

For a tag-summed pair first make the table with $\sum_\tau B_\tau$ at tag zero. Transfer the b entries for each other tag to their destination at coordinate zero, with opposite adjustments at tag zero. This preserves the summed table. At each tag glue all individual tables over b: for each fixed b, put the common total at the all-zero tuple and place each marginal difference from that point on its own coordinate axis. Signed integral entries are allowed.

Start $x=y=0$. The unwanted margins of $x+y-c$ and $x+g'-c$ have zero moment and hence belong to $I^2$, by $T^v-1\equiv v(T-1)\bmod I^2$. Correct the former with alternating rectangles in x,y at all other coordinates fixed; these produce products of two differences and so span $I^2$. They do not affect the latter. Correct the latter with rectangles in $x,g'$ with the other coordinates fixed, leaving the former and all specified margins unchanged. This proves the lifting assertion. With bounded input entries all these lifts may be bounded in terms of n and the bound alone, since the reduced time slice has fixed finite size.

### Uniform generators without spare directions

Take $\delta=0$. A pulse below means a prescribed margin at a single time, zero elsewhere, with the explicitly specified responses at other times. At every step lift by the preceding time-slice argument. We subtract the constructed solutions in the order given.

1. **The b margins.** At each time the collections $(B_\tau)_\tau$ are elements of the same fixed finitely generated lattice: each supported on units with sum zero, and $\sum_\tau\lambda(B_\tau)=0$. Use a fixed set of generators as pulses. Set $S=U_0=U_G=V_G=0$. For each i first use $V_{i,\tau}=B_\tau$ and compute $U_{i,\tau}$ from (7). Replace V at each tag and time by

```math
V_{i,\tau,j}=B_{\tau,j}+T^{\lambda(U_{i,\tau,j})}-1.
```

The added term has zero $\mathcal L$ and is killed by $P_{e_i}$ since its exponent is a multiple of $s_i$, hence of $e_i$ and of two. This gives exactly the compatibility of the first moments. The responses are bounded because the input was a single time pulse and every coefficient of $F_i$ has absolute value at most one.

2. **The two tag-summed pairs.** With B zero, S and $V_G$ have entries in $I_{00}$ at every time by (8)–(9). Each can be generated by single-time pulses from a fixed generating set of $I_{00}$, with $U_0$ or $U_G$ given by (7) and all other pairs zero. These are bounded compatible responses.

3. **The measurements.** With B zero, $\lambda(V_i)=\lambda(U_i)$, so this common sequence is a multiple of $s_i$ by (7); applying that equation again makes it a multiple of $s_i^2$, hence zero modulo d. Each $V_i$ therefore belongs to $I_{00}$ at every tag and time. Generate its values by pulses on one tag and time from a fixed generating set, using the corresponding response $U_i$ from (7). Again the response entries stay bounded and have the required zero moments and parity totals.

4. **No remaining margins.** With all those margins zero, the remaining integral kernel is independent at each time and defined by a fixed matrix. Use any finite generating set of that kernel.

This proves a uniform bound on the sum of positive entries at **each time and tag** of each generator. Long responses may occupy many different times, but never require a growing number of entries at any one time and tag. Denote the bound by $B_n$. Nothing used to bound it depends on u: the reduced table has $4+q$ A coordinates, the shifts of the short equations are fixed relative to one another, and the long polynomials only use the coefficient bound.

### Reinstating the spares

Choose u once and for all with $d^u\ge B_n$ and $q+u$ odd. Split each generator at each time and tag into pairs of opposite units by (6). Give each pair a distinct tuple of spare coordinates. This leaves every spare margin zero, and yields width one. The kernel of forgetting these tuples is generated in width one as well. In fact at each time and tag regard the entire reduced index as one variable and each spare as another. The kernel consists of arrays with all one-variable margins zero. Split each coordinate module into the span of a fixed point and the augmentation lattice. In the tensor decomposition the kernel consists precisely of summands containing at least two augmentation factors. Products of elementary differences in those factors and point vectors in the others give generators of width one. This completes the kernel proof.

## 5. Matching the largest active cost

**An upper witness with no competition for cells.** Take a from (11). In every time slice use the same entries. At tag zero put two entries $+1,-1$ at

```math
b=1+a,\ 1 \quad\text{respectively},\qquad
       c=x=y=g'=0,\qquad a_i=-1\ (1\le i\le q)
```

with all spares zero. Both b values are units as $\operatorname{rad}(d)\mid a$. We have $\delta=a$, $U_0=U_G=0,\ S=V_G=T^{1+a}-T$. These satisfy the short equations, since S is constant and $R\mid a$. For every measurement the margins at tag zero are $U_i=0,\ V_i=T^a-1$.

For direction i put at tag i the following table **constant in all variables except $a_i$**:

```math
z=j_i\, [T^{a_i}]P_{e_i}(1-T^a).                               \tag{13}
```

It is zero for inactive directions $e_i\mid a$; otherwise its maximum absolute entry is $j_i$. Its $U_i$ is $Cj_iP_{e_i}(1-T^a)$ by (2). Its $V_i$ is zero: the convolution of $1-T^a$ with the indicator of the units vanishes, because translation by a preserves that set. All other measured or short margins and the b and spare margins of this table vanish by summing first on $a_i$. Hence (7) holds by $F_i(1)=Cj_i$. Distinct tags make the width of the witness exactly the right side of (1).

The residue a generates every allowed residue in (11), so the witness together with the generators of §4 suffices. In particular taking $t=n$ gives $\delta=R$ on the valuation kernel, with phase of order n since m is coprime to n. By (9) this proves the assertion about the full phase exponent.

**The lower bound.** Fix any active i. Since the preceding witness has $\delta=a\not\equiv0\bmod e_i$, any generating set contains a vector with $\delta\ne0\bmod e_i$. Suppose it has width $M<j_i$. Reduce each $V_{i,\tau,j}$ by summing coefficients in each residue modulo $e_i$, keeping one vector of length $e_i$ per tag. At every time j the total moment of these vectors is $\delta\bmod e_i$ by (9)–(10). Each has sum zero. Thus their total squared Euclidean norm at each time is at least two.

Follow one reduced coefficient at one tag through time as a sequence of integers $b_j$ of mean $\mu$ and variance v. Its convolution by $F_i$, up to sign and a change of tag, is a coefficient sequence of $U_i$. Each such coefficient has modulus at most $CM<H_i$. Parseval and (3) therefore give

```math
1>\mu^2+c v,\qquad c=L e_i.
```

As $b_j^2\ge |b_j|$, one has $v\ge|\mu|-\mu^2$, and since $|\mu|<1$ it follows that $c|\mu|<1+|\mu|$. Consequently

```math
\frac c m\sum_j b_j^2
           <1-\mu^2+|\mu|(1+|\mu|)<2 .
```

Summing over the $Le_i=c$ choices gives time-averaged total squared norm strictly less than two, a contradiction. This proves $J_t\ge j_i$ for every active i and proves (1).

The tag shift and the spare directions serve different purposes. The former can be seen directly in (13): several saturated margins never draw on the same cell. The latter appear only in the zero-residue kernel: they let one absorb bounded integral corrections without paying even one additional unit of width. All constants, including the number of spares, are fixed before the dimension tends to infinity.
