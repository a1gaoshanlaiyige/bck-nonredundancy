# Which extension degrees can force a large Tate-source jump?
## A least-common-multiple law and the realization of arbitrary prime-power triggers

> **导读**　基域扩六次可以让生成所有幂上的算术 Tate 类所需的源幂激增，但不能到六次才第一次增大。八次则可以。本文刻画沿任意序列放大倍率无界的全部扩域次数集合，并在任意固定特征下用单个几何单簇实现有限组素数幂的精确触发。本文为研究稿，未经同行评议。

Let $X/\mathbf F_Q$ be an abelian variety of positive dimension. Write $J_t=J_t(X)$ for the least positive integer j for which the arithmetic Tate classes on $X,\ldots,X^j$ generate those on all powers over $\mathbf F_{Q^t}$. Use rational $\ell$-adic cohomology with $\ell\nmid Q$, linear combinations, cup products and homomorphism pullbacks and pushforwards over that same field. Intermediate powers are unrestricted. There are no arbitrary correspondence inputs.

There is a difference between a jump **at** degree six and a jump **for the first time** at degree six. The former can be large. The latter is impossible. At eight, however, the first jump can be as large as the general square-root order. More generally the following classification holds.

**Theorem A (universal laws).** For every X and all positive integers $a,b$,

```math
J_{\operatorname{lcm}(a,b)}\le\max(J_a,J_b),\qquad
                   J_a\le b\max(2,J_{ab}).                             \tag{1}
```

If no nonreal Frobenius root over degree a becomes real over degree ab, the second bound improves to $J_a\le bJ_{ab}$. In particular a first strict increase from $J_1$, if one occurs, is at a prime power.

**Theorem B (exact triggers).** Let $\mathcal P$ be a finite nonempty list of prime powers $r^{a_r}$, with $a_r\ge1$ and distinct underlying primes r. Write

```math
n=\prod_{r^{a_r}\in\mathcal P}r^{a_r},\qquad
   d=\begin{cases}n& n\text{ odd},\\ 2n& n\text{ even},\end{cases}
       \qquad g=d^2\varphi(d)m .
```

For any prime p, all sufficiently large m prime to n, and every integer $1\le j\le c_n\sqrt g$, there are ordinary principally polarized geometrically simple examples in dimension g over finite fields of characteristic p, with

```math
J_t=\begin{cases}
                 j&\text{some }r^{a_r}\in\mathcal P\text{ divides }t,\\
                 1&\text{otherwise}.
                       \end{cases}                                    \tag{2}
```

Here $c_n>0$ depends only on n. All settings j can be realized over a single field, with the same rational endomorphism field, no new homomorphisms under extension, and no collisions of Frobenius roots. For each n and m the same simultaneous conclusion holds over a positive-density set of prime fields, varying the characteristic. The order of the interval is optimal by [the general square-root bound](quadratic-extension-amplification.md), §§1–2. Dimension coprime to the trigger is **not** asserted here.

For instance, $\mathcal P=\{4,27\}$ gives the value one at 2, 3, 6, 9 and 18, but j at 4, 8, 12 and 27. The criterion is divisibility by a listed **whole power**, not just by a prime dividing n.

**Corollary (all sequences).** For an arbitrary sequence of positive-dimensional abelian varieties $X_i$ over finite fields set

```math
\mathcal U=\left\{t\ge1:
         \limsup_{i\to\infty} \frac{J_t(X_i)}{J_1(X_i)}=\infty\right\}.
```

The possible sets $\mathcal U$ are exactly the unions of the multiples of any collection of prime powers with positive exponent, including the empty collection and infinite collections. The realizations can have fixed characteristic, $J_1=1$, ordinary, principally polarized and geometrically simple, and can satisfy the stronger dichotomy: $J_t=1$ identically off the set and $J_t\to\infty$ at every t in it.

Indeed, (1) implies upward closure of $\mathcal U$ and that $\operatorname{lcm}(a,b)\in\mathcal U$ forces at least one of a and b in $\mathcal U$. So every member is a multiple of a prime power in the set. Conversely keep only the least exponent at each prime. For a nonempty collection take increasing finite sublists exhausting it, choosing m large enough in (2) that $j=i$ is available at step i. The empty set follows by taking $j=1$. We make no uniform square-root claim for an infinite list. The limsup in the necessity assertion matters: sequences from different trigger lists can be interleaved.

## 1. Proof of the universal laws

Use the [signed-count criterion](quadratic-extension-amplification.md), §1. At degree one orient each distinct nonreal conjugate pair of roots by choosing $\alpha_i$ in it and take each distinct real root as well. Write $b_i$ for its multiplicity and

```math
L^{(t)}=\left\{z\in\mathbf Z^h:\sum_i z_i\equiv0\bmod2,\quad
             \left(\prod_i(\alpha_i/\sqrt Q)^{z_i}\right)^t=1\right\}.
```

Here h is the number of labels. To get the actual lattice at t, merge the labels with the same powered root up to conjugation, inserting the corresponding sign on a nonreal output pair. At real outputs take all signs positive and keep integer counts; changing a real count by two is always allowed in the lattice. This merge maps $L^{(t)}$ **onto** the actual lattice at t: choose any lift by representatives, as parity and the normalized product descend. Width is the maximum of absolute coordinate divided by multiplicity. The actual $J_t$ is the least positive integer bounding widths of generators of the actual lattice. Real multiplicities are even, so the free adjustments by two have width at most one. All merges are width-nonincreasing, since a nonreal pair merging to a real root supplies twice its old multiplicity there.

Put $u=\operatorname{lcm}(a,b)$. Then

```math
L^{(u)}=L^{(a)}+L^{(b)}.
```

Indeed for $z\in L^{(u)}$ the multiples $(u/a)z,(u/b)z$ lie in the respective summands, and the two multipliers are coprime. Project to the actual lattice at u. Projecting via a or b gives the same result as direct projection except possibly for orientation differences by even integers on final real coordinates. Those differences are generated in width one. Thus the two systems of generators over a and b, projected to u and supplemented by these adjustments, generate the actual lattice there. This proves the first inequality in (1).

For the second, start at degree a as base field and use $L^{(b)}$ before merging the b-th powers. We claim this has generators of width at most $\max(2,J_{ab})$. For a generator after merging, first reduce its real coordinates to zero or one, using the adjustments by two. Lift any nonreal output count by distributing it, with appropriate signs, among its input labels: the integral capacities at width $J_{ab}$ add to the required capacity. A real parity can be put on any single label. In the kernel for nonreal outputs the elementary signed differences of input labels suffice; for real outputs the kernel modulo parity is generated by differences and by twice any single basis vector in each fibre. These lie in the pre-merge lattice and have width at most two, at most one if no nonreal input becomes real. This proves the claim.

The original normalized product on this pre-merge lattice takes values in the b-th roots of unity. Its kernel is the actual lattice at degree a. Write an element of the kernel as a word in the preceding generators and their negatives; partition this word into subwords of length at most b with product one in the phase group. One repeatedly removes a zero-sum segment among the first b entries by the pigeonhole principle on partial products, taking the whole remainder when its length is smaller. Each subword has width bounded by b times the generator bound. This proves (1).

The real-root qualification cannot simply be dropped. Over $\mathbf F_3$ the elliptic curve $y^2=x^3-x$ has four points and normalized roots $\pm\mathrm i$. The width at degree one is four; at degree two the roots merge to a real root of multiplicity two, giving width one.

## 2. The construction behind (2)

We develop the margin construction of [An entire interval over one endomorphism field](full-interval-on-one-endomorphism-field.md), hereafter **Interval**. There a nonzero moment at any prime costs a large width. Now a **smaller modulus** is used only in the rows carrying a long convolution. This permits the moment to be nonzero, even of large order, while still invisible to the costly rows. For example, for a trigger $2^a$ the phases are taken modulo $2^{a+1}$ but the convolution sees only residues modulo four. The even case requires preserving the two components of a bipartite graph.

Write

```math
A=\mathbf Z/d,\quad \Delta=A^\times,\quad
   e=\begin{cases}\operatorname{rad}(n)& n\text{ odd},\\
                   2\operatorname{rad}(n)& n\text{ even},\end{cases}
         \qquad s=d/e .
```

Thus e and d have exactly the same prime divisors, $e\ge3$, and $4\mid e$ when d is even. Define $E=\{4,\ldots,m-1\}$ or $\{4,\ldots,m-2\}$, choosing its cardinality to have the parity of d. Put

```math
H=d\varphi(d)(j-1)+d,\quad F(Z)=\sum_{k\in E}\sigma_k Z^k,
       \quad F(1)=H,\quad
       \min_{\rho^m=1,\ \rho\ne1}|F(\rho)|=R>16,\qquad R\ge\sqrt e\,H.  \tag{3}
```

The signs $\sigma_k\in\{-1,1\}$ exist for j in the asserted range by the tuning argument of Interval §1: the [flat Littlewood theorem](https://annals.math.princeton.edu/2020/192-3/p06) on an interval of length $m-O(1)$ and changing a uniformly random prescribed number $O(\sqrt m)$ of positive entries gives the required small positive sum, with all nontrivial m-th-root values changed by $o(\sqrt m)$ simultaneously. That argument works without change with five omitted indices: their contribution to a nontrivial geometric sum is bounded by five. The initial signs may be negated. The parity of $d\varphi(d)(j-1)$ is even and $H$ is a multiple of d.

### Arithmetic input

The group of oriented labels is

```math
G^+=(A^2\rtimes\Delta)\times C_m ,
```

where $\Delta$ multiplies both entries of $A^2$. Use a vertex sign table $\mathcal S$ on $G^+/\Delta=A^2\times C_m$. At $(x,v;k)$ the input under translation by $u=(h,c,b;j')$ is

```math
((x-h)/b,(v-c)/b;k-j').
```

Suppose the translates are all distinct even up to sign, and all settings have the same identity sign. We use the following form of Interval §§2–3. The lattice giving $J_t$ is generated in the least positive integral width for the counts $z_u$ satisfying

```math
\sum_{u\in G^+} z_u\mathcal S(u^{-1}\cdot)=0,\qquad
                           t\sum_{u=(h,c,b;j')} b z_u=0\bmod d.       \tag{4}
```

All multiplicities are one.

For clarity, here are the parameter checks for the extension to even composite n. Take $\theta$ a primitive d-th root, whose square has order n. The construction in Interval §2 uses an imaginary quadratic field M split at p and disjoint from $\mathbf Q(\theta)$, then **two** d-th roots of independent norm-one Kummer classes in M, chosen to have d-th roots in $\mathbf Q_p$; the independence follows from prescribing valuation one at separate split primes. The multipliers lift fixing the two roots and act on $\theta$ by their usual exponents. Complex conjugation inverts the two roots and commutes with those lifts and the translations. Adjoin a fresh totally real cyclic field of degree m split at p. This gives a CM field K of degree $2g$, group $G^+\times\langle\iota\rangle$ with $\iota$ conjugation, and a chosen decomposition group contained in $\Delta$. These arguments require no oddness of d.

The signs then give products $\beta$ of conjugates of one prime-power generator in the decomposition field, using its conjugate on the negative signs. Their valuations are the translated signs after centering. Distinct translates up to sign imply that all positive powers of the Weil numbers $\theta\beta^l$ generate K, for a common positive exponent l. The unit-root twists contribute exactly the second condition of (4); the first condition makes the total even and cancels the untwisted products after normalization. As in Interval §3, l may be chosen to obtain simultaneous principal polarizations. Specifically a common nonzero valuation of all $\beta/\bar\beta$ gives the common Kummer character $\theta^2$ on their $n^h$-th roots for sufficiently large h. The tower argument uses $1+n^A$ with A sufficiently large, at least two, so the 2-adic component when present is $1\bmod4$, with no exception to the open-subgroup argument. A prime acting by this character composed with conjugation gives $l=(q+1)/n^h$, where q is that prime, and $(\beta/\bar\beta)^l\equiv\theta^{-2}$ there. This is the inert-prime alternative of [Howe, Theorem (1.1)](https://arxiv.org/pdf/2001.05111#page=2). The simultaneous prime-field variant of Interval §3 instead takes one common prime generator with prescribed ray residues, using only the common identity sign. Thus the same K works for all settings; [ordinary Honda–Tate](https://math.mit.edu/~poonen/papers/allorders.pdf#page=5) gives geometric simplicity, and [Tate's homomorphism theorem](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf#page=1) shows there are no new homomorphisms on extension.

### The table

Write $[u]$ for the list in the v-coordinate which is $-1$ at u and $+1$ elsewhere. Write $[u]_e$ for the list which is $-1$ on all residues congruent to u modulo e, $+1$ elsewhere. Use the following table at each x:

```math
\begin{array}{c|c}
       k&\text{sign list}\\ \hline
       0 &[x]\\
       1,2 &[1],\ -[1]\ \text{respectively}\\
       3 &\text{constant }-1\text{ at }x=0,\quad+1\text{ otherwise}\\
       k\in E &\sigma_k[1+x]_e\\
       \text{remaining row, if any} &\text{constant }+1 .
  \end{array}
```

All identity signs are negative. In particular the rows with the single exceptions at x and 1 are **not** reduced modulo e.

## 3. The exact equations on margins

Write the counts as $z_{j,h,c,b}$; j is now a running row index. Summing the first equation of (4) on v gives

```math
\sum_{c,b} z_{j,h,c,b}=0
                                 \qquad\text{for every }j,h .            \tag{5}
```

Indeed the resulting table depends on x only via $x=0$, hence gives ordinary convolution on $A\times C_m$. With an m-th root $\rho$, its transform at a nontrivial x character is $-2d\rho^3$, and at the trivial x character it is

```math
d\big[(d-2)(1+\rho-\rho^2+\rho^3)+(d-2s)F(\rho)
                                     +\varepsilon d\rho^{m-1}\big],
```

where $\varepsilon=1$ if there is a remaining row and zero otherwise. This is positive at 1 and nonzero elsewhere by $d-2s\ge d/3$ and (3). Equation (5) also shows that two translates cannot be opposite and can coincide only at fixed j and h. Taking $x=h$, rows zero and one of the shifted table then recover c and $c+b$ from the single exceptional points. Thus the arithmetic input applies.

Use the integral group ring $\mathbf Z[A]=\mathbf Z[T]/(T^d-1)$, its augmentation ideal $I=(T-1)$, and put

```math
\begin{aligned}
 U_j(h)&=\sum_{c,b} T^c z_{j,h,c,b},&
 V_j(h)&=\sum_{c,b} T^{c+b}z_{j,h,c,b},\\
 \widehat U_j&=\sum_h T^{-h}U_j(h),&
 \widehat V_j&=\sum_h T^{-h}V_j(h),&
 S_j&=\sum_h V_j(h).
 \end{aligned}
```

All belong to I by (5). Let $P_e$ first sum the coefficients on each residue class modulo e and then **repeat** each such sum on all s lifts. Equivalently $P_e$ multiplies by $\sum_{l=0}^{s-1}T^{le}$. It preserves I and commutes with shifts. As in Interval §4 the full valuation equation of (4) is equivalent to (5) and

```math
S_j=\kappa\in I\ \text{independent of }j,\qquad
                  \widehat U=-F*P_e\widehat V .                         \tag{6}
```

Here $(F*b)_k=\sum_{l\in E}\sigma_l b_{k-l}$. In fact after (5) the exceptional vertices give

```math
T^x\big(\widehat U_k+(F*P_e\widehat V)_k\big)+S_{k-1}-S_{k-2}=0 .
```

In the long rows the condition on the translated vertex is $v\equiv c+b+x-h\bmod e$, since b is a unit. Subtracting the equations at $x=0,1$ gives (6), because no nonzero element of I is invariant under T.

**The graph restriction.** At a fixed j,h the two margins give the row and column sums of an integer table with allowed cells $(c,c+b)$ for $b\in\Delta$. If d is odd the bipartite graph is connected. If d is even there are two components: even rows to odd columns, and odd rows to even columns. Indeed two rows with compatible parity have a common neighbour: avoid both residues at each odd prime dividing d and take the required opposite parity when d is even, using the Chinese remainder theorem. The same holds for columns.

Consequently, in the even case, writing $L(v)$ for the sum of the even coefficients of $v\in I$, we must have

```math
L(U_j(h))=-L(V_j(h)).
```

This is sufficient by the connectedness within each component. In both cases one may realize an elementary difference in one margin with zero opposite margin in width one, provided its endpoints have the same parity when d is even: use a common neighbour. For fixed margins the kernel is generated in width one by alternating simple cycles, by decomposing a signed integral circulation.

For even d, $L(T^h v)=(-1)^h L(v)$ and $L(P_e v)=s L(v)$. Thus $L(\widehat U_j)=-L(\widehat V_j)$ and (6) forces

```math
L(\widehat V_j)=0 .                               \tag{7}
```

Indeed the scalar sequence equals its convolution by $sF$, and $1-sF$ is invertible on the cyclic rows by (3) and $H\ge d$. In terms of V this says exactly that the even-coefficient totals of its even h slots and odd h slots agree in each row.

**The phase.** Use the moment $\lambda(v)=\sum_i i v_i\pmod d$ on I. It is invariant under T, its kernel is $I^2$ since $T^i-1\equiv i(T-1)\bmod I^2$, and $\lambda(P_e v)=s\lambda(v)$. Therefore $\lambda(\widehat V_j)=\lambda(\kappa)$, and the moment of V minus that of U summed over all slots gives

```math
\sum b z_{j,h,c,b}=m(1+sH)\lambda(\kappa)\pmod d .     \tag{8}
```

For even d the moment is even by (7). Both m and $1+sH$ are units modulo d. Thus the allowed moments for degree t form the subgroup generated by

```math
a=\frac{d}{\gcd(n,t)}\quad\text{modulo }d.             \tag{9}
```

For even d this formula includes the parity restriction, since the subgroup of even residues has order n. Sections 4–5 below realize the indicated moments. The key arithmetic observation is

```math
e\nmid a
           \quad\Longleftrightarrow\quad
                   r^{v_r(n)}\mid t\ \text{for some prime } r\mid n .  \tag{10}
```

At any odd r one loses the r factor of e precisely when t kills the whole r-part of n. At two, e has two factors of two, one of which is always retained by a.

## 4. Generating the low-cost moments

We show directly that all solutions with $\lambda(\kappa)$ in any subgroup generated by a divisor $a\mid d$ satisfying $e\mid a$ are generated in width one. In particular this covers moment zero, with $a=d$.

**Changing lifts.** First keep V fixed. With $\widehat U$ fixed, changes of U are generated by moving a single elementary difference between two h slots, with compensating shift to keep the aggregate fixed. In the even case take differences whose endpoints have the same parity. This suffices since the change in each slot has zero sum on each parity separately; after shifting by $T^{-h}$ this remains true. These moves lift in width one by common neighbours. The changes keeping both margins fixed are the cycles described in §3.

**V changes with $\kappa=0$.** The rows of V are independent apart from their eventual correction to $\widehat U$. In a single row, use differences

```math
V(h)=D,\qquad V(k)=-D,\qquad
                              D=T^u-T^v,\quad h\ne k.
```

For odd d there are no restrictions. For even d use either endpoints u,v of the same parity or slots h,k of the same parity. These moves generate: the condition $S_j=0$ together with (7) means that the totals $L(V(h))$ sum to zero within each parity of h. Transfer these totals by one fixed cross-parity difference within each such group. What remains has zero total separately on even and odd indices in each slot and can be generated by same-parity differences transferred between any slots.

If u,v have compatible parity (including all odd d), take zero U in the input row. Otherwise h and k have the same parity. Use cells giving

```math
U(h)=T^x-T^y,\quad U(k)=-T^{k-h}(T^x-T^y)
```

together with the prescribed V. For this choose x with both x and $x+k-h$ neighbours of u, and similarly y for v. This is possible by the same two-residue avoidance, since $k-h$ is even. The opposite parity of u and v ensures the two cells in each slot are distinct. The aggregate $\widehat U$ on that row is zero.

In either case $\widehat V$ is the sum of at most two elementary differences with compatible parity. In the cross-parity case group together the two shifts of $T^u$, and separately those of $T^v$. Hence $P_e\widehat V$ is the sum of at most $2s\le d$ such differences. In each output row required by (6), assign them with the required sign to distinct h slots in U, compensating for the h shifts, leaving V there zero. The output rows do not meet the input row since $0\notin E$. This gives width-one lifts.

**The common value.** For any elementary difference D repeat

```math
V_j(1)=TD,\qquad V_j(0)=-D
```

in every row, all other slots zero. Then $\widehat V=0$, and these changes generate the values $\kappa\in I^2$. To lift, use any two cells with opposite signs giving D on the column side, translating both endpoints of the cells by one for slot 1 and taking the negatives of the untranslated cells for slot 0. This also gives $\widehat U=0$ and width one. Finally realize the required moment generator a by taking $V_j(0)=T^a-1$ in every row and zero U. This uses a common neighbour, and $P_e(T^a-1)=0$ since $e\mid a$. Together these constructions prove the claim.

## 5. Paying exactly for the first visible moment

Suppose $e\nmid a$ in (9). We claim

```math
J_t=\left\lceil\frac{H}{d\varphi(d)}\right\rceil .
                                                                         \tag{11}
```

By (3) this is the prescribed j. We first give a lower bound on every solution whose moment is nonzero modulo e. The subsequent construction of moment a ensures every generating set needs such a solution.

Let the width of the solution be M. Each coefficient of $\widehat U_j$ has absolute value at most $d\varphi(d) M$. Reduce the coefficients of $\widehat V_j$ to e slots by summing in each residue class. This reduced integer vector has sum zero and nonzero moment modulo e, hence squared length at least two in every row.

Suppose $d\varphi(d)M<H$. Follow one of the e reduced coefficients through the m rows as a sequence of integers $b_j$ with mean $\mu$ and variance v. Its convolution by F, up to sign, is a coefficient sequence of $\widehat U$. By Parseval and (3),

```math
1>\mu^2+(R/H)^2 v .
```

Put $c=(R/H)^2$. Since $b_j^2\ge|b_j|$, one has $v\ge|\mu|-\mu^2$. Using $|\mu|<1$, this gives $c|\mu|<1+|\mu|$, so

```math
c\,m^{-1}\sum_j b_j^2
                  <1-\mu^2+|\mu|(1+|\mu|)<2 .
```

Summing over the e slots gives mean squared length less than $2e/c\le2$, a contradiction. This proves the bound.

**An integral capacity construction.** For the reverse bound take $M=\lceil H/(d\varphi(d))\rceil$. It suffices to give one solution with moment a and width M, by the zero-moment case of §4. Use the same table in every cyclic row, so constancy of $\kappa$ is automatic. The desired aggregate margins are

```math
\widehat V=T^a-1,\qquad
             \widehat U=H P_e(1-T^a)=H\sum_{i\in eA}(T^i-T^{i+a}).
                                                                        \tag{12}
```

Reindex each slot by subtracting h from both endpoints. This preserves the allowed edges. We construct a single aggregate table realizing (12), in disjoint pairs of cells with opposite entries of magnitude at most $dM$. Each pair can then be split among the d slots with the same subdivision of its two entries and individual magnitude at most M. Every slot has total zero; undoing its shift preserves this and gives the required aggregate margins.

Write $N_x$ for the columns neighbouring row x. All i in $eA$ have $N_i=N_0$ and $N_{i+a}=N_a$. The two sets of rows are disjoint. Choose integers $0\le t_v\le dM$ for $v\in N_0$ summing to H, possible by capacity. If a is a unit require $t_a\ge1$. For each i in $eA$ and v in $N_0$:

* Put $+t_v$ in $(i,v)$. Its opposite goes to $(i+a,v)$ for $v\in N_0\cap N_a$, otherwise to $(i+a,a-v)$. The involution $v\mapsto a-v$ exchanges $N_0\setminus N_a$ and $N_a\setminus N_0$, so these cells are all distinct.
* For each $v\in N_0\setminus N_a$ choose a common neighbour row $x_v$ of v and $a-v$; for even d this works since a is even. It lies outside both $eA$ and $a+eA$, since neither row type is adjacent to both columns. Use row $x_v+i$ to cancel the imbalance of the two columns by an opposite pair, except that for $i=0,\ v=a$ cancel one unit less. For a fixed v these rows are distinct as i varies. Different v use disjoint column pairs.

When a is a unit, the exceptional pair leaves precisely the desired column sums at a and zero. When a is not a unit, columns 0 and a have not been used anywhere, since neither lies in $N_0\cup N_a$. Add the entries $+1,-1$ there, in a common neighbour row. This is possible again by parity and the Chinese remainder theorem. The added pair has no row effect. This proves (12), with all pairs disjoint, and hence (11).

The equations also show why an unconstrained change from n to its radical would not work. The character in (8) must retain modulus d so that the full depth of each prime power is meaningful. Only the large convolution in (6) should forget that depth. Combining (10)–(11), §4 and the simultaneous arithmetic construction proves Theorem B.
