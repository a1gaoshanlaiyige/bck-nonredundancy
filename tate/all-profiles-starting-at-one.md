# A finite test for every Tate-source profile starting at one
## Cyclic phase metrics, an integral transport test, and ordinary geometrically simple realizations

> **导读**　基域只用一次幂，扩二次要三次幂、扩三次要二次幂，扩六次反而又只用一次幂。这不是谱碰撞的假象。这里给所有从 1 起步的扩域取值表一个有限的充要检验，并在任意指定特征下由单个普通主极化几何单簇实现。本文为研究稿，未经同行评议。

Over the base field one copy suffices. Over a quadratic extension three copies are necessary. Over a cubic extension two are necessary. Over the sextic extension one again suffices. There need be no new endomorphisms in any extension, and even a single ordinary principally polarized geometrically simple variety can do this.

Here we classify the **whole function** of the extension degree, including its decreases. There is a finite weighted graph test. The necessity is valid even if Frobenius roots coalesce, and the sufficiency does not require any coalescence. The single assumption on the original source power is that it equals one.

For a positive-dimensional abelian variety $X/\mathbf F_Q$, write $J_t$ for the least positive j such that, over $\mathbf F_{Q^t}$, the arithmetic Tate classes on $X,\ldots,X^j$ generate those on all powers. Use rational $\ell$-adic cohomology for $\ell\nmid Q$, linear combinations, cup products and pullbacks and pushforwards by homomorphisms over the indicated field. Intermediate powers are unrestricted. No arbitrary correspondences are supplied. This concerns the generation of invariant cohomology and does not assert that particular Tate classes are algebraic.

## 1. The test and its consequences

Write $C_n=\mathbf Z/n$ additively. A **unit-invariant length** w on $C_n$ is a nonnegative integer function vanishing exactly at zero, invariant under multiplication by all units, and satisfying $w(x+y)\le w(x)+w(y)$. In particular it gives a translation-invariant metric. Write $c_d$ for its common value on the elements of order d, including $c_1=0$. Put

```math
B_w(d)=\min_{\substack{E\subseteq\{e:e\mid d\}\\
                           \operatorname{lcm}(E)=d}}
                  \max\big(\{1\}\cup\{c_e:e\in E\}\big),
                 \qquad d\mid n,                                       \tag{1}
```

with empty least common multiple one. Equivalently one increases a threshold until the elements it pays for in the order-d subgroup generate that subgroup.

**Classification.** A function $t\mapsto J_t$ starting at 1 occurs if and only if for some n and unit-invariant length w it is

```math
J_t=B_w(\gcd(t,n)).                           \tag{2}
```

One may take n to be the least period of the function. Its first period must depend only on the greatest common divisor with n. For a proposed periodic function with this property there is **no search over lengths**: the procedure below decides (2).

Every such function can be realized, in any prescribed characteristic, by a single ordinary principally polarized geometrically simple variety with no new homomorphisms or root collisions in any extension. There is a set of dimensions of positive natural density where this is possible. In each such dimension the construction also works over a positive-density set of prime fields, varying the characteristic. A finite list of lengths for fixed n may be realized simultaneously with one base field and one rational endomorphism field. The bounds on the dimension can depend on the full finite list. Moreover, along each fixed length w we can realize every length $k w$ with $1\le k\le c_w\sqrt g$, simultaneously. In the resulting profiles every entry at a divisor greater than one of the phase order is multiplied by k, but $J_1$ stays one. This order of growth is sharp by the [general square-root bound](quadratic-extension-amplification.md), §§1–2.

**Finite procedure.** For proposed positive values $j_d$ on the divisors of n, with $j_1=1$, mark the divisors

```math
\mathcal D=\{d>1:d\mid n,\quad
          \operatorname{lcm}\{e\mid d:e<d,\ j_e\le j_d\}<d\}.
```

On $C_n$ give every step of order $d\in\mathcal D$ length $j_d$. Take shortest-path distance from zero to get $w_*$. These steps generate: in particular every prime power dividing n is marked. Accept if and only if $B_{w_*}(d)=j_d$ for every $d\mid n$.

To prove the procedure, if $B_w=j$ and d is marked, any winning set in (1) must include d itself. Thus $c_d=j_d$ for marked d, giving $w\le w_*$ by the triangle inequality. Conversely $B_{w_*}(d)\le j_d$ by induction: use the single step for marked d, and for unmarked d take the union of winning sets for the proper divisors occurring in the displayed least common multiple. Hence the test is necessary and sufficient. If (2) holds with period n and the least period is $n'$, then $n'\mid n$. Restrict w to the order-$n'$ subgroup. This gives precisely the old values on divisors of $n'$, since all subgroups involved lie there. For an arbitrary t, the old formula has the same value at $d=\gcd(t,n')$ as at t: indeed one can choose $t'\equiv t\bmod n'$ with $\gcd(t',n)=d$ by the Chinese remainder theorem, avoiding every additional prime power. This proves the least-period assertion.

**A sharp bound for every decrease.** For $s\mid t,\ 1<s<t$ and $J_1=1$,

```math
J_s\le D(s,t)J_t,\qquad
   D(s,t)=\begin{cases}
       3& s\text{ even and }t/s\text{ has an odd prime factor},\\
       2&\text{otherwise}.
   \end{cases}                                                        \tag{3}
```

Take a winning collection of orders $e\mid\gcd(t,n)$. Intersect each corresponding subgroup with the order-$\gcd(s,n)$ subgroup. The resulting subgroups generate the latter by taking prime parts. A generator of each intersection can be written as a sum of at most three generators of the original group of order e. Every residue mod odd e is a sum of two units, and for even e every even residue is such a sum and every odd residue is a sum of three units. This follows by avoiding at most two residues at each odd prime and then using the Chinese remainder theorem. Three rather than two can thus be necessary only for an even e whose full 2-part is retained while an odd factor is removed, proving (3).

Both cases are attained for **each** eligible pair. When $D=3$, take an odd prime r dividing $t/s$, use $n=2r^{v_r(s)+1}$ and give every unit cost one, taking the resulting word length. The order-$\gcd(s,n)$ subgroup has an even order but all elements carrying its 2-part are odd nonunits of $C_n$, costing three. When $D=2$, use $n=t$ and again give units cost one. The target at s is a nontrivial proper subgroup containing no units, so (3) is sharp there too. For $s=1$ the best bound is one.

**The six-degree example, exactly.** For $n=6$ write $A=J_2,\ B=J_3,\ C=J_6$. The triples in (2) are exactly the positive integers satisfying

```math
|A-B|\le C\le\max(A,B),\qquad B\le2C .              \tag{4}
```

Indeed the costs of orders 2 and 3 must be A and B. If $C<\max(A,B)$ the cost at the units must be C. The triangle inequalities give (4); when $C=\max(A,B)$ they are automatic. Conversely take the costs at 3, at $\pm2$, and at $\pm1$ to be A, B and C respectively. The only nontrivial triangle inequalities are $|A-B|\le C\le A+B$ and $B\le2C$. Formula (1) gives the desired values. Hence the two constants 3 and 2 in (3) are sharp: take $(A,B,C)=(3,2,1)$. More generally $(3k,2k,k)$ occurs for every positive integer k.

## 2. Necessity, including powered-root collisions

Use the [signed-count criterion](quadratic-extension-amplification.md), §1, and the pre-merge notation of [Prime-power triggers](prime-power-triggers.md), §1. Orient the distinct nonreal Frobenius pairs by $\alpha_i$, keep the distinct real roots as additional labels, and write $b_i$ for multiplicities. For integral signed counts of even total put

```math
\theta(z)=\prod_i(\alpha_i/\sqrt Q)^{z_i},\qquad
         \|z\|=\max_i\left\lceil |z_i|/b_i\right\rceil .
```

Let $\Lambda$ consist of the even-total counts having root-of-unity phase. Equivalently these are the even-total counts with zero normalized finite valuations, by the product formula and Kronecker's theorem. The image is a finite cyclic group $C_n$, since even total makes the phase belong to the Frobenius splitting field. Write $\Lambda_t$ for the preimage of its subgroup killed by t. These are lattices **before merging**.

Under the assumption $J_1=1$, the least positive width generating $\Lambda_t$ is exactly $J_t$. Indeed the projection onto the actual lattice is onto and width-nonincreasing. Lift actual generators at that width by distributing nonreal counts among the original labels with the appropriate signs, and taking only a parity representative on each real output. The kernel up to these parities is generated by signed differences in each fibre, and twice a single basis vector at real-output fibres. The only possible cost above one for these extra moves is $2e_i$ at an input of multiplicity one becoming real. But $2t e_i\in\Lambda_1$, so some width-one generator of $\Lambda_1$ has its i-th coordinate equal to $1$ or $-1$. Flip that entry: the resulting word is in $\Lambda_t$, since the normalized powered root is $1$ or $-1$. Their difference gives $2e_i$ in the span of width-one moves. This proves the equality of widths.

Let w be the minimal width of any count in $\Lambda$ representing a given phase. It is a length by subadditivity of the rounded width above. The Galois group acts by signed permutations preserving multiplicities, and acts on the phase by conjugation because the total is even. Its restriction to the cyclotomic subfield generated by the phases gives all unit powers. Thus w is unit-invariant. The kernel of the phase map is already generated in width one, so the only further question is generation of the order-$\gcd(t,n)$ subgroup. This gives (1)–(2).

## 3. Turning a length into one equivariant convolution

To prove sufficiency we first build a finite test with integral coefficients. It will matter that the test is a **single convolution**, not a family of separate inequalities. It will also matter that a signal distributed over several tags cannot evade the test.

Set

```math
R=2\,\operatorname{rad}(3n),\quad d_0=Rn,\quad d=d_0^2,
    \qquad A_0=C_{d_0},\quad A=C_d,\quad\Delta=A^\times .
```

Let $W=\max(1,\max w)$. Extend w from $R C_n\subset A_0$ to a length h on $A_0$ by $h(Rx)=w(x)$, setting h equal to W off that subgroup. This is unit-invariant and satisfies the triangle inequality: if only one summand is outside the subgroup the result is outside, and if both are outside their total cost is $2W$.

### A small duality argument

Let $\mathcal F$ be the finite set of integer functions f on $A_0$ with values in $[-W,W]$ and

```math
|f(x)-f(y)|\le h(x-y).
```

For any integral vector v of sum zero on $A_0$,

```math
\max_{f\in\mathcal F}\sum_x v_x f(x)
                       \ \ge\ h\left(\sum_x x v_x\right).              \tag{5}
```

Indeed match its positive units to its negative units so as to minimize the sum of h-distances. On the complete directed graph with edge lengths $h(x-y)$ add, for each matched positive a and negative b, the directed edge $a\to b$ of length $-h(a-b)$. There is no negative cycle: a simple such cycle would reassociate the matched endpoints with strictly smaller total cost, by the triangle inequality on the intervening ordinary paths. Distances from zero are integral, lie between $-W$ and W by the two ordinary edges to and from zero, and define a member of $\mathcal F$ attaining equality on every matched pair. The total matched cost is at least the right side of (5).

### A binary convolution that tests a whole stack of layers

We need a *binary* test so that one common sign sequence can later amplify all tests at once. Choose an odd prime $H>8W+3$ not dividing d. For a large integer b put $P=\mathbf F_3^{b|\Delta|}$, with b blocks, each indexed by $\Delta$. An element $a\in\Delta$ acts on each block by left regular permutation times the scalar $a\bmod3$. This is defined since $3\mid d$; it preserves the dot product. Set

```math
Y=P\times P\times C_2,\qquad N_Y=|Y|.
```

Use the diagonal action on the two P factors and the trivial action on $C_2$ and on $C_H$.

We claim there exists a binary array $K(s,y,x)$ on $C_H\times Y\times A_0$, invariant under $(s,y,x)\mapsto(s,ay,ax)$, zero on $y=0$, with the following properties:

* For each tag y the column sums $f_y(x)=\sum_s K(s,y,x)$ are 1-Lipschitz with respect to h.
* If the integral array $v(s,y,x)$ has sum zero over x for each s,y and

```math
\sum_{y,x} x v(s,y,x)=\delta\in A_0
                                    \quad\text{for every }s,
```

then for ordinary additive convolution

```math
\|K*v\|_\infty\ge h(\delta).                \tag{6}
```

In particular if every layer is the same difference at a and zero at tag zero, the first property gives the matching upper bound $h(a)$. The second property must hold even if every layer is different.

### Fourier estimates and sparse supports

Start with the indicator

```math
K^0(s,(u,u',\epsilon),x)
                  ={\bf1}_{s=0}\,{\bf1}_{x=0}\,{\bf1}_{\epsilon=0}\,
                                            {\bf1}_{u\cdot u'=0}.
```

Its column sums are Lipschitz since every nonzero distance is at least one. For the unnormalized Fourier transform every coefficient has absolute value at least $\sqrt{N_Y}/(3\sqrt2)$. Indeed, writing $M=|P|$ and $\omega$ for a primitive third root, at P frequencies $a,a'$ the sum is

```math
\frac{M^2}{3}{\bf1}_{a=a'=0}
                +\frac M3\big(\omega^{a\cdot a'}+\omega^{-a\cdot a'}\big).
```

This follows by inserting the three additive characters for the dot-product constraint. The other frequencies make no difference. Reset the entire tag-zero array to zero, changing each Fourier coefficient by at most one.

Let $\mathcal B$ be the finite set of binary matrices on $C_H\times A_0$ with 1-Lipschitz column sums. Independently for each nonzero tag orbit under $\Delta$, with probability $\eta=(\log N_Y)^{-2}$ replace its current values as follows. On a free orbit choose a uniformly random member of $\mathcal B$ at a representative and transport it equivariantly; on a nonfree orbit replace by zero. Otherwise keep the old values. The transported matrices are in $\mathcal B$ by unit invariance. At every frequency **nontrivial on $A_0$** the expectation is $1-\eta$ times the starting coefficient: the uniform random matrix has constant mean $1/2$ by complementation.

With probability tending to one all these Fourier coefficients have absolute value at least $\sqrt{N_Y}/10$. Each orbit's centered contribution to either real component is bounded by a constant depending only on n and H, with variance $O_{n,H}(\eta)$. The exponential-moment argument of [Exact extension profiles](exact-extension-profiles.md), §1, with $t\asymp_{n,H}1/(\eta\sqrt{N_Y})$ sufficiently small, bounds a deviation $0.03\sqrt{N_Y}$ by $2\exp(-c_{n,H}/\eta)$. A union bound over at most $2Hd_0N_Y$ real components suffices. Since v has vanishing coefficients at frequencies trivial on $A_0$, Parseval gives

```math
\|K*v\|_\infty\le W
           \quad\Longrightarrow\quad
           \sum_{s,y,x}|v(s,y,x)|^2\le 100 H d_0 W^2=:B .             \tag{7}
```

### Independent matrices on every small support

With probability tending to one we also have this property: for any $k\le B$ distinct tags $y_1,\ldots,y_k$ and any list $M_i\in\mathcal B$, some common shift z satisfies $K(\cdot,z-y_i,\cdot)=M_i$ simultaneously for every i.

For a nonidentity multiplier a, a fixed vector in each regular block is determined by at most half the entries (the cycles have length at least two). Thus the fixed set in Y has size at most $2\sqrt{N_Y}$. In particular every affine equation $(1-a)z=y_i-a y_j$ discards at most this many shifts. Outside $O_{n,B}(\sqrt{N_Y})$ bad shifts, the tags $z-y_i$ are nonzero and in distinct free orbits, by using these equations including $i=j$. Greedily select $\gg_{n,B}N_Y$ such shifts with disjoint sets of orbits: after choosing one shift at most $k^2|\Delta|$ others share an orbit. Each selected shift has independent probability at least $(\eta/|\mathcal B|)^k$ of supplying all the requested matrices. The failure probability is exponentially small in $N_Y/(\log N_Y)^{2B}$. There are only polynomially many lists for fixed n and H, proving the assertion.

### The median trick

Fix one successful K. For a possible violation of (6), (7) shows that at most B tags occur, since v is integral. Therefore **any** binary matrices $M_y(s,x)$ on those tags with Lipschitz column sums obey

```math
\sum_{s,y,x} M_y(s,x)v(s,y,x)<h(\delta).
```

Indeed prescribe the matrices reflected in both s and x by the common-shift property, and evaluate the convolution at $(0,z,0)$. Reflection preserves the column condition.

Write $r=(H-1)/2$ and let $m_{y,x}$ be the median of the H entries in a column. Denote the total positive and absolute negative deviations from these medians over all columns by $E_+,E_-$. In each column select the r largest entries; the column sums of the mask are constant, hence allowed. The resulting test is

```math
r\sum_{y,x}m_{y,x}+E_+
              =(1-r/H)E_++(r/H)E_-\ge (E_++E_-)/3
```

by total sum zero. Hence $E_++E_-<3W$. Fewer than $3W$ entries differ from their medians, so at least one layer is the entire median array. It has zero sum in x at every tag and total moment $\delta$.

Apply (5) to the median at each tag, obtaining functions $p_y\in\mathcal F$. Now select $r+p_y(x)$ entries in each column, including all positive deviations and excluding every negative one. There is room because $r-W>3W$ and $H-r-W>3W$. The mask has Lipschitz column sums. Its test is

```math
\sum_{y,x}p_y(x)m_{y,x}+E_+
       \ \ge\ \sum_y h\left(\sum_x x m_{y,x}\right)
       \ \ge\ h(\delta),
```

a contradiction. This proves (6).

## 4. Implementing the tags over finite fields

We use [Exact extension profiles](exact-extension-profiles.md), hereafter **Profiles**, §§2–4. We give all changes, since in this proof the multiplier acts on the tag, and the arithmetic realization must respect that action. To avoid a name clash with the test K, call the endomorphism field E.

Use one measurement and u spare directions with $l=1+u$ odd. Put

```math
N=4+l,\quad C=\varphi(d)d^{N-1},\quad
  G^+=((A^N\times Y)\rtimes\Delta)\times C_{mH},\qquad
  g=|G^+|=d C N_Y Hm .                                                 \tag{8}
```

Here m is sufficiently large and coprime to $dlH$; u is a fixed constant chosen in §6 so that $H\nmid l$. Identify cyclic time with $C_m\times C_H$ by reduction. As in Profiles the vertices have coordinates
$(v,X_0,Y_0,G,X_1,\ldots,X_l;\ y,j)$, with $y\in Y$ and $j\in C_{mH}$. The control variables $X_0,Y_0$ denote the X and Y of that table, not tags. The multiplier acts on the A variables by scalar multiplication and on Y as in §3.

For clarity the following are the additional field details. Use an imaginary quadratic M split at the given p and disjoint from $\mathbf Q(\mu_d)$, and start over $L=M\mathbf Q(\mu_d)$. Adjoin N independent d-th roots of elements of M of norm one as in [An entire interval over one endomorphism field](full-interval-on-one-endomorphism-field.md), §2, with the generators sufficiently close to 1 at p. For each of the $2b$ regular blocks of P in the two factors add a family of cube roots indexed by $\Delta=\operatorname{Gal}(L/M)$. Specifically take a fresh rational prime split completely in L; by weak approximation choose $v\in L^\times$ with valuation one at a selected prime above it, zero at all other primes above it and at the other families' auxiliary primes, and sufficiently close to 1 at every prime above p. Use all

```math
y_a^3=a(v/\bar v),\qquad a\in\Delta ,
```

where the bar is genuine complex conjugation. The d-th root generators are likewise units at the new auxiliary primes, which may be selected away from their support. Each radicand has a valuation-one witness where all others have valuation zero, so [Kummer theory](https://www.jmilne.org/math/CourseNotes/FT.pdf#page=75) gives the full product $A^N\times P^2$. Equivalently use the d-th power classes of the d-th root radicands and the $d/3$ powers of the cube root radicands. Multipliers lift by fixing the first N roots and permuting the cube roots regularly: the indicated monomials form a basis. Their conjugation action on cube-root translations includes the cyclotomic scalar modulo three, as required. Complex conjugation inverts each chosen root (all have absolute value one), giving an independent central involution. At p take all roots in the local field of L on the branches sufficiently close to 1. The cube roots are then permuted exactly as their radicands by decomposition automorphisms, since those close branches are unique. This works also at $p=3$, by taking the initial neighbourhood small enough. Hence the chosen decomposition group is contained in $\Delta$.

Supply the final $C_2$ tag factor and $C_{mH}$ by two fresh real cyclic fields split at p as in Profiles §2. We now have the Galois CM field E with group $G^+\times\langle\iota\rangle$, where $\iota$ is conjugation. Use the same construction of Weil numbers with twist a primitive $d_0$-th root, and require the same identity sign for the whole list of tables. The Kummer polarization argument, or its prime-field ray-class variant, is unchanged: it uses only the common nonzero valuation, the action on the twist and the central involution. Thus [Howe's criterion](https://arxiv.org/pdf/2001.05111#page=2) applies. Once distinct signed translates are checked, [ordinary Honda–Tate](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5) and the signed lattice give the valuation equation and phase of Profiles (4). In particular the normalized phase exponent will be n, not the exponent of the much larger tag group.

## 5. Encoding the binary test by sign rows

For $1\le k\le c_w\sqrt g$, with $c_w>0$ sufficiently small, choose signs $\sigma_j\in\{0,1,-1\}$ on $C_m$ zero at $0,\ldots,l+8$, with

```math
\sigma(1)=C k,\qquad
       \min_{\rho^m=1,\ \rho\ne1}|\sigma(\rho)|\ge c\sqrt m,\qquad
    D_*=\left(\frac{c\sqrt m}{C k}\right)^2>8Hd_0N_Y W^2 .            \tag{9}
```

Here $\sigma(Z)=\sum_j\sigma_j Z^j$. Indeed take a flat polynomial with this tuned sum on $m-1$ positions by [Interval](full-interval-on-one-endomorphism-field.md), §1; $Ck$ is even. Delete any of the bounded number of forbidden entries still used and restore the sum by deleting at most that many further entries of the surplus sign. Both signs occur with multiplicity comparable to m. The perturbation of any Fourier value is bounded, so (9) holds after choosing the constants.

Use the short rows $0,\ldots,l+8$ of Profiles (5), taking $q=1$, with the zero tag interpreted as $0\in Y$. The first measurement row is at time zero. At time $j\in C_{mH}$ with $\sigma_{j\bmod m}\ne0$, use the sign

```math
\sigma_{j\bmod m}\big(1-2K(j\bmod H,y,v-X_1-1\bmod d_0)\big).
```

These rows cannot meet the short list. All unused rows are positive. The binary property here is essential: several exceptional pairs can be marked in a row but each sign is still $1$ or $-1$.

### The equations

As in Profiles, the label with multiplier b and tag $\tau$ acts inversely by sending the tag y to $b^{-1}(y-\tau)$. Write c for the translation of v, $h_i$ for that of $X_i$, and $a_i=c-h_i$. At layer s in a shifted long row the exceptional term translates to

```math
K(s,y-\tau,v-X_1-a_1-b\bmod d_0);
```

indeed the multiplier on the pair is removed by equivariance. In particular after summing over v the table is again an ordinary convolution on time and tag, independent of b. The nonvanishing check of Profiles §3 applies: the short tagged singletons contribute $1+\rho+\cdots+\rho^{l-1}$ for an $mH$-th root $\rho$ after dividing the transform by two and reducing at a prime over two; each long exception has $d/d_0=d_0$ lifts and contributes zero, and tag-independent exceptions disappear since $N_Y$ is even. The remaining geometric sum is nonzero as $\gcd(l,mH)=1$ and l is odd. Thus each time and tag has zero total, and the short rows distinguish all translates even up to sign.

For precision put $x=c-h_{X_0},\ y'=c-h_{Y_0},\ g'=c-h_G$. Denote margins by the variable counted; for example the margin of $a_1+b$ sums the signed entries having each prescribed value of $a_1+b$. Let U,V be the margins of $a_1,a_1+b$ at each time and tag. Sum V on residues modulo $d_0$ to form the arrays $v_j$ on $Y\times A_0$. For arrays on $Y\times A_0$ let $\operatorname{rep}$ repeat each entry at all its lifts to $Y\times A$. In the identification of time with $C_m\times C_H$ the measurement equation is

```math
U=-\operatorname{rep}\big(\sigma *_{C_m}
                           (K*_{C_H\times Y\times A_0}v)\big).           \tag{10}
```

The other equations, unchanged from Profiles (7), are:

* The $a_i$ margins for $i>1$ are zero at each time and tag.
* Summed over tags, the margins of $x,y',x+y'-c,x+g'-c$ are zero. Write $U_0,S$ for the tag-summed margins of $c,c+b$, and $U_G,V_G$ for those of $g',g'+b$. Then

```math
U_{0,j}+S_{j-1}-S_{j-2}=0,\qquad
                        U_{G,j}+P_R V_{G,j-1}=0 .
```

Here $P_R$ sums coefficients on residues modulo R and repeats each sum on the lifts.

These are equivalent to the full valuation equation and the zero totals as in Profiles §3: the nontrivial v-characters separate the slopes. In particular the equivalence uses the entire tag-valued equation, not just its sum.

Write $\lambda(u)=\sum x u_x\bmod d$ and $\mathcal L(u)=\sum_{x\ {\rm even}}u_x$ on a zero-sum margin. As in Profiles §§3–4, all the paired margins have zero $\mathcal L$. For (10), indeed $\mathcal L(U)=-\mathcal L(V)$, and every output parity total is $d_0$ times an integer combination of input parity totals, since $d_0$ is even; use repeated divisibility. The short equations force

```math
\sum_{\tau}\sum_{\text{entries at }j,\tau} b z
                    \equiv \lambda(S_j)=\delta\bmod d,\quad
       R\mid\delta,\qquad
       \sum_{\tau,x} x v_j(\tau,x)\equiv\delta\bmod d_0                \tag{11}
```

independently of j. The last assertion uses that $\lambda(U)$ is a multiple of $d_0$ at every time and tag: repeating a zero-sum vector on its lifts in (10) gives this property and translations preserve its moment. The normalized phase, under the identification with $C_n$, is $mH\delta/R$ modulo n.

## 6. The zero class and all phase lengths

**Bounded generators.** The sublattice $\delta=0\bmod d$ has width-one generators for sufficiently large fixed u by the proof of Profiles §4. Here are the uniformity checks for (10). After forgetting the spare directions, the one-time lifting problem for the margins is identical: the even sums of paired margins must be opposite and their moment difference must be the moment of the b margin B, summed over tags for the tag-independent pairs. The short zero margins require $\lambda U_0=\lambda U_G=0$. The b fibres and the two rectangle corrections of Profiles §4 realize these prescriptions.

At a single input time use a pulse for $(B_\tau)_\tau$ of total moment zero. Start with $V=B$ and compute U by (10); correct V by $T^{\lambda(U)}-1$ in each tag and time, writing $T^j$ for a unit at residue j. This does not affect (10) because the exponent is a multiple of $d_0$. Responses to a pulse are bounded in terms of the finite coordinates only: a single row contributes at most $N_Yd_0$ taps. With B removed the short pairs are generated by the previous single-time pulses; for the measurement now $\lambda(V)=\lambda(U)$, hence a multiple of $d_0$, and (10) makes the moment a multiple of $d_0^2=d$ on applying it again. Pulse generators of the zero-moment, zero-parity sublattice give bounded responses. The remaining kernel has a fixed matrix per time. Splitting pairs of opposite entries over the spare tuples and using the width-one tensor kernel of Profiles §4 proves the assertion. The bound determining u depends only on n and Y, not on the number of occupied times, C, m or k.

**Upper witnesses.** For any multiple a of R modulo d, at tag zero use the two entries $+1,-1$ at $b=1+a,1$ respectively, with $c=x=y'=g'=0,\ a_1=-1$, all spares zero, repeated at every time. Both b values are units. The short equations hold since $R\mid a$, and v is the difference at a and zero at tag zero. On all other tags $\tau$ put entries

```math
z=k\big(f_\tau(a_1)-f_\tau(a_1-a)\big),                  \tag{12}
```

with arguments of the column sums $f_\tau$ reduced modulo $d_0$. These entries are independent of all other variables and time. Summing over $a_1$ gives zero. The margin V from (12) vanishes since translation by a preserves the units b, and its U is C times the displayed value. Since the inputs are constant in both time coordinates, convolution with K sums its H layers. Consequently (9) gives (10), also at tag zero since $f_0=0$. The width is at most $\max(1,k h(a))$, with $\delta=a$. In particular $a=d_0$ supplies the additional residue needed to generate the zero phase with width one, and $a=R$ verifies that the phase exponent is exactly n. As $mH$ is prime to n and w is unit-invariant, $h(a)=w(mH a/R)$.

**A matching lower bound.** Put $a_*=h(\delta)=w(mH\delta/R)>0$ and suppose a solution has width $M<k a_*$. At any fixed first-time coordinate in $C_m$ the array v on $C_H\times Y\times A_0$ satisfies (6), since (11) gives the same residue on every layer. Therefore at least one of the $Hd_0N_Y$ entries of $K*v$ there has absolute value at least $a_*$.

Follow any one of these coordinates through $C_m$ as an integer sequence of mean $\mu$ and variance V. Its convolution with the signs has absolute value at most $CM<C k a_*$, since C entries contribute to each U. By (9), (10) and Parseval,

```math
\mu^2+D_* V<a_*^2 .                              \tag{13}
```

We must have $|\mu|\le a_*-1/2$. Otherwise let $h'=a_*-|\mu|\in(0,1/2)$. Integrality gives $V\ge h'(1-h')$, by taking the expectation of $x(x-1)\ge0$ for the integer difference x from the nearer signed endpoint. But (13) gives $D_*V<2a_*h'$, contradicting (9).

Thus the fraction of times at which this coordinate has absolute value at least $a_*$ is at most $4V<4 W^2/D_*$. The union over the $Hd_0N_Y$ coordinates cannot cover all times by (9). This contradicts (6).

We have realized exactly the length $kw$ and $J_1=1$. For any finite list of w use one sufficiently large H, one sufficiently large block size b in §3, one number u of spare directions, then a common m and the simultaneous arithmetic inputs. Formula (1) gives every $J_t$ without further choices. For $n=1$ the same proof works with the trivial length, or one may use an ordinary elliptic curve for the constant profile.

The distinction between the two time coordinates matters. The short coordinate H realizes integer Lipschitz tests by a binary array, and the median argument prevents a loss from splitting signals among its layers. The long coordinate m multiplies the entire length by the same integer k without any rounding loss. In particular the nonmonotone ray $(J_1,J_2,J_3,J_6)=(1,3k,2k,k)$ reaches square-root order. This is a uniform interval along any fixed ray, not a dimension-uniform simultaneous assertion for all possible ratios of the entries.
