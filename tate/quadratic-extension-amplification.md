# A quadratic extension can make the first power insufficient by a square-root factor
## Sharp-order amplification of arithmetic Tate source powers

> **导读**　扩域既会增加可用的 Tate 类，也会增加待生成的类。这里两边都按新基域计算：即使扩域后没有新的有理同态，起初只需一次幂，二次扩域后也可能需要与维数平方根同阶的幂。所有阿贝尔簇都遵守同阶上界。本文为研究稿，未经同行评议。

For an abelian variety $X/\mathbf F_Q$ of positive dimension g in characteristic p, fix a coefficient prime $\ell\ne p$. Write $J_1=J(X)$ for the least positive integer j such that the rational $\ell$-adic **arithmetic Tate classes** on $X,\ldots,X^j$ generate those on all self-powers. Allow linear combinations, cup products, and pullbacks and pushforwards by homomorphisms over the base field. Neither depth nor the dimensions of intermediate powers are bounded. There are no arbitrary correspondence inputs. Put $J_t=J(X_{\mathbf F_{Q^t}})$, using this new base field both for the classes and for the homomorphisms.

Field extension can give access to more classes on the first power. It also gives us more classes to generate. How much harder can the second effect make the problem?

**Theorem.** For every X and every positive integer t,

```math
J_t\le \lceil 120\sqrt g\,J_1\rceil .                    \tag{1}
```

There is no restriction on the Galois group in this upper bound. In the other direction, for **every** prime p and $m=2^s,\ s\ge3$, there is an ordinary principally polarized product over a finite field of characteristic p, of dimension $5m^2-4m$, with

```math
J_t=
                 \begin{cases}
                      1 & t\text{ odd},\\
                      m/4 & t\text{ even}.
                 \end{cases}                                              \tag{2}
```

Its simple factors are geometrically simple and pairwise geometrically nonisogenous. The Frobenius splitting field is multiquadratic. The same values are possible in every larger dimension. In particular, for each p in **every exact dimension** $g\ge288$,

```math
\frac{\sqrt g}{4\sqrt{20}}<
 \sup_{X:\ J_1=1}J_2\ \le\
 \sup_{X,\ t\ge1}\frac{J_t}{J_1}
 \ \le\ \lceil120\sqrt g\rceil,
```

where X ranges over finite fields of this characteristic. The lower bound holds already in the ordinary principally polarized multiquadratic family. The order of growth, not the constant, is the point.

In the examples the labels do not collide under any extension. Nor does the change depend on gaining new homomorphisms. A single minus sign cuts the lattice of relations down by index two. When the sign disappears, **every representative** of the missing coset is wide. In dimension 288 one gets $1\to2$; in dimension 1216 one gets $1\to4$; the effect is unbounded.

These statements concern generation of invariant cohomology, not whether the classes are algebraic.

## 1. From field extension to a rounding problem

Choose one eigenvalue $\alpha_i$ from each nonreal conjugate pair on first cohomology, and also take each distinct real eigenvalue. Let $b_i$ be its multiplicity and n the number of coordinates. Real roots have even multiplicity by the alternating polarization pairing, so $n\le g$. Put

```math
\theta(z)=\prod_i(\alpha_i/\sqrt Q)^{z_i},\qquad
 L=\{z\in\mathbf Z^n:\ \sum_i z_i\text{ even},\ \theta(z)=1\},\qquad
 \|z\|_b=\max_i |z_i|/b_i .
```

Then $J_1$ is the least positive integer bounding the widths $\|z\|_b$ of a generating set of L. This is the [signed-count criterion](mixed-abelian-characteristic.md), §2, whose argument does not require an abelian Galois group.

Here are the details to fix the convention. Over a splitting coefficient field, the cohomology of a power is exterior on its first cohomology and Frobenius is semisimple. Count the wedge factors at each label, taking the difference on conjugate pairs and the count modulo two at real roots. Even total degree and product of normalized eigenvalues one are exactly the Tate condition. Pullback preserves counts, cup adds them, and pushforward preserves differences and real parities by duality, since the top counts are balanced and the real top counts even. The lost vectors $2e_i$ on real blocks have width at most one. A signed vector of width at most j is realizable on the j-th power, taking real entries modulo two. This works also for its negative.

Conversely [Tate's homomorphism theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) gives the full spaces of Frobenius-equivariant maps on first cohomology after linear extension, in the contravariant direction. Integral Hom points are Zariski dense in their span, and exterior pullback is polynomial. Thus in the linear span of pullbacks we can use arbitrary block maps, including independent placement of wedge factors. Represent a sum by disjoint placements in a sufficiently large power. Pad by balanced pairs and pairs at real roots, available on the first power, until the counts equal the target plus the top counts of a common number of additional copies. This is possible because the excess needed, after taking enough copies, is nonnegative and balanced or real-even. Project off the extra top wedges. Linear-span equality descends to the coefficient field, proving the criterion.

Before merging eigenvalues after extension, form

```math
L\subseteq L^{(t)}
             =\{z:\ \sum_i z_i\text{ even},\ \theta(z)^t=1\}.
```

These two lattices have the same real span since $tL^{(t)}\subseteq L$. Sending each coordinate to the new pair of $\alpha_i^t$, with the appropriate orientation sign, and to its actual label with sign + at a real image, gives the new relation lattice as the image of $L^{(t)}$. Indeed the coordinate map is onto free coordinates, preserves parity and intertwines the phases. A nonreal pair merging to a real label contributes twice its old multiplicity there. Therefore this map cannot increase weighted width.

Choose a real basis of the span from generators of L of width at most $J_1$. We do not assert that it is an integral basis. Divide row i of the basis matrix by $J_1 b_i$; the result A has n rows, at most n columns and entries of absolute value at most one. For each $z\in L^{(t)}$, write z in the real basis and round the coefficients using §2. Subtracting that integral combination leaves a representative of the same coset modulo L of width at most $120\sqrt n\,J_1$. Together with the original generators they generate $L^{(t)}$. This proves (1), including the case of the zero span where no rounding is needed.

## 2. The rounding estimate

We give the short discrepancy argument, following the partial-colouring method of [Spencer](https://doi.org/10.1090/S0002-9947-1985-0784009-0). For an $n\times d$ matrix A as above, any real x has an integral rounding y with

```math
\|A(x-y)\|_\infty\le120\sqrt n .
```

It suffices to give a signing with that bound on each subset of columns. Indeed, for dyadic x, round the odd numerators at the finest scale up or down according to such a signing, and repeat. The scale factors sum to less than one. General x follows by approximation and a constant subsequence of the finitely many possible roundings.

For k active columns, give them independent uniform signs and bin each row sum by its nearest multiple of $D=16\sqrt{k\log(2n/k)}$, natural logarithms. The integer bin B satisfies, for $u\ge1$ integral,

```math
\Pr(|B|\ge u)\le 2\exp\big(-(u-\tfrac12)^2D^2/(2k)\big)
                 \le2(2n/k)^{-32u},
```

by the exponential moment bound $\cosh v\le e^{v^2/2}$. With $\rho=(2n/k)^{-8}\le1/256$, comparison with the probability distribution proportional to $\rho^{|j|}$ gives the entropy in bits

```math
H(B)\le\log_2\frac{1+\rho}{1-\rho}
                +\frac{2\rho^4}{1-\rho^4}\log_2(1/\rho)
            \le4\rho .
```

By subadditivity the joint entropy is at most $4n\rho\le k/64$. Some joint bin has at least $2^{63k/64}$ signings; a Hamming ball of radius $\lfloor k/4\rfloor$ has at most $2^{0.82k}$ elements. Half the difference of two signings in the bin differing on more than $k/4$ columns gives a partial signing of row cost at most $D/2$. Iterating on the remaining columns gives total cost at most

```math
8\sqrt n\sum_{j\ge0}(\sqrt3/2)^j
             \sqrt{\log(2e)+j\log(4/3)}
       <120\sqrt n .
```

Here we bounded $k\log(2n/k)$ by the increasing majorant $k\log(2en/k)$; the final estimate follows by Cauchy–Schwarz with geometric weights.

## 3. A prism with character labels

We now construct (2). Work additively over $\mathbf F_2$ with $V=\mathbf F_2^s$ of order m. Let $H=V\times V$, $N=m^2$, identifying the character space $H^*$ with the same vector space using the standard dot product. Select

```math
Y=\{(u,v)\in H^*:v\ne0\},\qquad r=|Y|=m(m-1).
```

The sum of these distinct nonzero labels in $H^*$ is zero. Indeed this holds for each fixed v by $s\ge3$.

Index the vertices of a prism graph by Y, in any order. It consists of two cycles of length $r/2$ with corresponding vertices joined by rungs. It is cubic, connected, and cannot be disconnected by removing one or two edges. To check the last assertion, if neither rim loses two edges then both remain connected and some rung survives; otherwise every vertex on the damaged rim still has its rung. Denote its edge set by E.

Enlarge $H^*$ to a binary vector space $D^*$. Assign a character $\xi_e$ to each edge, so that these characters are distinct and outside $H^*$, and

```math
\sum_{e\ni y}\xi_e=y\qquad(y\in Y).                \tag{3}
```

First solve (3) in $H^*$ by a spanning tree: assign zero off the tree and successively solve leaves. The final equation holds by zero total sum. For the extra component take the coordinate evaluation at e on the binary cycle space of the graph, using its dual as a direct summand. The sum at a vertex is zero. Each evaluation is nonzero, and no two evaluations coincide: after deleting any second edge, the first is still on a cycle by the connectivity just checked. This proves (3). If desired, a linear projection of the extra component into $O(\log r)$ binary dimensions suffices: a random projection to k bits kills each specified nonzero evaluation or pairwise difference with probability $2^{-k}$, and there are fewer than $(|E|+1)^2$ tests.

Write $D=(D^*)^*$, with its projection to H, and $\chi_\lambda(x)=(-1)^{\lambda(x)}$ for $x\in D$. The central sign function, inflated from H, is

```math
F(h)=1-2\mathbf 1_{h=0}.
```

Its N translates are distinct even up to sign. Its unnormalized Fourier coefficients are $N-2$ at zero and $-2$ elsewhere on $H^*$.

For each y the four labels $y,\xi_{e_1},\xi_{e_2},\xi_{e_3}$, with its three incident edges in any order, are distinct and nonzero and sum to zero. Their rank is three since a binary space of dimension two has only three nonzero vectors. The sign function at y is

```math
A_y(x)=\tfrac12\big(-\chi_y(x)+\chi_{\xi_{e_1}}(x)
                            +\chi_{\xi_{e_2}}(x)+\chi_{\xi_{e_3}}(x)\big).
```

The four summands inside the parentheses have product $-1$, so the result is always a sign. Translation realizes all eight possible patterns of coefficient signs of product $-1$, since the character rank is three. Orient the four pairs of opposite translates by taking the first coefficient negative. The four resulting columns of signs give a matrix B with

```math
B=\begin{pmatrix}
 -1&-1&-1&-1\\
 1&1&-1&-1\\
 1&-1&1&-1\\
 1&-1&-1&1
 \end{pmatrix},\qquad B^{\mathsf T}B=4I.                                  \tag{4}
```

The actual Fourier coefficients of these functions are the columns divided by two. Distinct vertices have distinct supports, and the central support differs from all of them.

## 4. A common Weil-number construction

Choose a multiquadratic CM field K with Galois group $\langle c\rangle\times D$, c complex conjugation, p completely split, and c generating inertia at some finite prime. Concretely, for a basis of the real part use distinct square roots of positive primes congruent to $1\bmod8p$; adjoin $\sqrt{-\eta}$ with a further prime $\eta\equiv-1\bmod8p$. Dirichlet's theorem supplies the primes. The square classes are independent, and $-\eta\equiv1\bmod8$ also handles $p=2$. At $\eta$ only the imaginary quadratic factor ramifies.

Choose a prime $\mathfrak p$ above p and a positive exponent f with $\mathfrak p^f=(\gamma)$, and put $Q=p^f$. Then $\mathrm N_{K/\mathbf Q}\gamma=Q$ since p splits and K is CM. For any sign function A on D set

```math
\pi(A)=\prod_{x:\ A(x)=1} x\gamma\
                \prod_{x:\ A(x)=-1} x\bar\gamma ,
```

where x acts as a Galois automorphism and the products together use one factor for each $x\in D$. This is integral and $\pi(A)\overline{\pi(A)}=Q$. At $x\mathfrak p$ the slope of $\pi(A)$ is $(1+A(x))/2$; at the conjugate prime the slope is complementary. Translation of A gives the Galois action of D, and negating A gives complex conjugation. Consequently equality of these Weil numbers, or of their positive powers of any fixed degree, forces equality of the corresponding sign functions. The same test of distinctness remains valid when a whole orbit is multiplied by $-1$.

Use $\pi(F)$ and the $\pi(A_y)$ as Weil numbers, **multiplying exactly one vertex Weil number by $-1$**. The oriented roots are the N central translates and the four columns at each vertex. There are no real roots and no collisions for any power. By the [ordinary Honda–Tate criterion](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5), each orbit occurs with multiplicity one on an ordinary simple factor. Indeed half the roots are p-adic units, so their product supplies the unique unit term in the middle coefficient of the corresponding minimal polynomial. The orbit degrees remain unchanged after every field extension, so the factors are geometrically simple and pairwise geometrically nonisogenous.

Each individual Weil field is a CM subfield of K where c acts nontrivially. Thus the inertia at $\eta$ still maps onto complex conjugation, giving finite ramification over the maximal real subfield. By [Howe's Theorem (1.1)](https://arxiv.org/pdf/2001.05111#page=2) each simple isogeny class contains a principally polarized representative over the same base. Their product X is principally polarized and

```math
\dim X=N+4r=5m^2-4m .
```

The field of definition here need not be prime.

There is an exact phase identity, not just a test up to roots of unity. Give each oriented label j its translated function $A_j$, ignoring the one vertex twist for the moment. An integral vector of signed counts $w_j$ has zero normalized valuations precisely when

```math
\sum_j w_j A_j=0 .                          \tag{5}
```

In particular $\sum_j w_j$ is even. Expanding the untwisted product in terms of $x\gamma,x\bar\gamma$, their two exponents are both $\tfrac12\sum_j w_j$ at every x. Thus the normalized product equals one exactly. The sole remaining phase after extension of degree t is

```math
(-1)^{\,t\sum_{j\text{ at twisted vertex}} w_j}.
                                                                            \tag{6}
```

Conversely, a Tate relation after extension must satisfy (5) by valuations. These computations use the same $\gamma$ in all factors; assigning unrelated Weil numbers with the same slopes would not suffice.

## 5. The even lattice is generated on the first power

Write z for the N central counts indexed by $h\in H$ and $t_y\in\mathbf Z^4$ for the four counts at vertex y. Define

```math
(a_y,b_{y,e_1},b_{y,e_2},b_{y,e_3})^{\mathsf T}=B t_y .
```

At every vertex these four entries have the same parity. Equation (5), at an edge frequency, is exactly

```math
b_{y,e}+b_{y',e}=0,\quad e=yy'.
```

By connectedness all entries at all vertices have one common parity. This is the parity measured by (6) when t is odd.

On the central frequencies, (5) is

```math
(F*z)(h)+\tfrac12\sum_{y\in Y}a_y\chi_y(h)=0 .
```

Summing gives $\sum_h z_h=0$ since $N-2\ne0$ and the y are nonzero. Hence

```math
z_h=\tfrac14\sum_{y\in Y}a_y\chi_y(h).            \tag{7}
```

The edge equations and (7) exhaust (5). Throughout this construction all multiplicities are one; width is measured on z and the **original** counts $t_y$, not on the transformed entries.

Orient each edge arbitrarily. In the even case put $a_y=2u_y$, and write the two endpoint values b as $2v_e$ and $-2v_e$, respectively. The only integrality conditions are

```math
u_y+\sum_{e\ni y}v_e\equiv0\bmod2\quad(y\in Y),
           \qquad \sum_y u_y\equiv0\bmod2 .                                \tag{8}
```

Indeed $t_y=B^{\mathsf T}(a_y,b_{y,e_1},b_{y,e_2},b_{y,e_3})^{\mathsf T}/4$, and (7) gives the second condition, already implied by summing the first.

The vectors $\mathbf e_i\pm\mathbf e_j$ for distinct vertices generate all u with even sum: differences move entries to one coordinate and a sum and a difference give twice a unit vector. Lift each pair by putting $v_e=1$ along a simple path joining its vertices and zero elsewhere. Equation (7) gives $|z_h|\le1$; at each vertex at most two of the four inputs to $B^{\mathsf T}$ are nonzero and each has modulus two. Hence these moves have width one.

After subtracting these lifts, u is zero and the remaining v reduces modulo two to an even subgraph. It is generated by simple cycles with unit entries and doubled single edges: decompose the mod-two subgraph into cycles and subtract their lifts. These moves have z zero and vertex widths at most one. Thus every even relation is generated at width one, proving (2) for odd t.

## 6. The missing coset

For even t the phase (6) disappears. If the common parity is odd, every $a_y$ is nonzero. Parseval in (7) yields

```math
\frac1N\sum_h z_h^2=\frac1{16}\sum_y a_y^2
                      \ge\frac{m(m-1)}{16}.
```

Since $\sqrt{m(m-1)}>m-1$ and $4\mid m$, the integral width is at least $m/4$. We construct one such vector attaining the bound. This suffices: the parity is a homomorphism to $\mathbf Z/2$, whose kernel was treated in §5.

Take the restriction of the quadratic sign $(-1)^{u\cdot v}$ to Y:

```math
a_{(u,v)}=(-1)^{u\cdot v}\qquad (v\ne0).
```

For $h=(x,d)\in V\times V$, summing first over u gives

```math
\sum_{(u,v)\in Y}(-1)^{u\cdot v+u\cdot x+v\cdot d}
          =\begin{cases}
             0 & x=0,\\
             m(-1)^{x\cdot d} & x\ne0.
            \end{cases}
```

Thus z is integral with width $m/4$.

Choose the two b entries on each edge to be opposite signs. At a vertex we want

```math
a_y\prod_{e\ni y} b_{y,e}=-1 .                   \tag{9}
```

These conditions are compatible: among the a entries precisely $m(m-1)/2$ are negative, so their product is one; the edges contribute $(-1)^{3r/2}=1$; and $(-1)^r=1$. Starting from any opposite endpoint signs, changing both signs on an edge toggles the equations at its two endpoints. A spanning tree therefore solves them all by leaf elimination. By (4) the sign vectors of product $-1$ are precisely the columns of B and their negatives. Thus every $t_y$ is a signed unit vector. This attains the Parseval bound and proves (2).

To raise the dimension by any nonnegative integer, one may enlarge $D^*$ before §4 and use that many extra independent characters as sign functions. Each gives a distinct ordinary elliptic factor. Its own frequency forces its signed coordinate to vanish in (5), so nothing changes. Finally, for given $g\ge288$ take the largest dyadic m with $5m^2-4m\le g$. Then $g<20m^2-8m<20m^2$, proving the stated lower bound in every such dimension.

## 7. What the jump measures

All the root labels remain distinct after every positive power. Thus the Frobenius centralizers on first cohomology do not enlarge, and by Tate's theorem neither do the rational Hom spaces. The jump is caused entirely by the new coset of relations. The lower bound would be lost if we counted only the largest coordinates of one convenient system of generators; the Parseval argument applies to **every** odd lift. Conversely we did not need a basis of small generators on the original field: the rounding argument only uses their real span.

The construction also works over a positive-density set of **prime fields** for each fixed size, if the characteristic is allowed to vary. First fix the multiquadratic field with its ramified imaginary prime as in §4 without prescribing p. Take rational primes splitting completely in its Hilbert class field (or a Galois closure thereof). The Chebotarev density theorem gives positive density, p splits in K, and its primes there are principal by the Hilbert class field theorem. We may therefore take $f=1$. This is not a claim about prime fields in every prescribed characteristic.
