# Primitive weird numbers in every large dyadic layer

> **导读**　对每个充分大的 k，本篇给出至少常数倍 2ᵏ/k 对素数 p < q，使 2ᵏpq 是原始怪数。我们不要求在两个指定的平方根尺度窗口各找到一枚素数，而让两个更短的窗口反向滑动。关键是两次位移的乘积保留了整倍数信息，恰可用二次相位估计处理。结论对应 Erdős 470(ii)，不涉及奇数能否为怪数。本文为研究稿，未经同行评议。

## 1. A prime-pair criterion and the result

Call $n$ weird if $\sigma(n)>2n$ and it is not a sum of distinct proper divisors of itself. It is primitive weird if no proper divisor is weird. We give a proposed proof of the infinitude asked about by [Benkoski and Erdős, pp. 621–622][BE], in fact with all the proper divisors deficient. This is the question indexed as [Erdős 470(ii)][FC], also [Amato, Hasler, Melfi and Parton, Conjecture 1.1][AHMP]. It is **not** the question whether an odd weird number exists. This is a research draft, not externally refereed. No priority claim is intended.

**Theorem.** For every sufficiently large integer $k$ there are

```math
\gg 2^k/k
```

distinct pairs of odd primes $p<q$ such that $2^kpq$ is primitive weird. One can take both primes asymptotic to $2^{k+2}$.

The family with two odd primes is classical; in particular, [Melfi][Me] deduced infinitude conditionally on conjectural bounds on gaps between consecutive primes. We do not assume a conjecture on prime gaps. Instead of asking for primes at prescribed spots on a square-root scale, we slide a pair of shorter intervals in opposite directions over a longer interval. The product of the two relevant lengths is the size of the primes. At just this resolution a bilinear sum has resonances: two shifts have product close to an integer multiple of the central prime scale. We retain these resonances, reducing them to quadratic phases instead of treating the shifts as independent.

Write $M=2^{k+1}-1,\ X=2M$. Put

```math
p=X-u,\qquad q=X+v,\qquad
 w=\frac{u-v}{2}+\left\lfloor\frac{uv}{X}\right\rfloor,\qquad
 r=uv-X\left\lfloor\frac{uv}{X}\right\rfloor .
```

For positive odd $u,v=o(X)$, the excess of $n=2^kpq$ is

```math
\Delta=\sigma(n)-2n=M(1+u-v)+uv=M+wX+r .
```

Suppose $p,q$ are prime, $0\le w=o(X)$, and

```math
wv<r<M-(w+1)u.                                  \tag{1}
```

Then $wq+M<\Delta<(w+1)p<pq$. A sum of distinct proper divisors equal to $n$ would leave a complementary sum equal to $\Delta$. The latter cannot use even one multiple of $pq$, so it must have the form $a+bp+cq$ with $0\le a,b,c\le M$. But $b+c\le w$ and $b+c>w$ are both impossible. This proves weirdness. The maximal proper divisors $2^kp,2^kq$ have negative excesses $M-p,M-q$; the third has excess

```math
(2^k-1)(1+p+q)-pq\sim -X^2/2.
```

Thus every proper divisor is deficient, by monotonicity of $\sigma(d)/d=\sum_{e\mid d}1/e$ under divisibility.

For a numerical check take $k=22,\ X=16777214,\ (u,v)=(18825,18819)$. The primes $16758389,16796033$ can be tested by trial division through 4100. One gets $w=24$ and

```math
411493399<412987924<418959725
```

for the two bounds on the excess.

## 2. The local prime estimate

Use the Fourier convention $e(x)=\exp(2\pi i x), \widehat f(\xi)=\int f(t)e(-\xi t)\,dt$, and write $P=\log X$. Fix a nonnegative smooth even function $\phi$ of integral one supported on $[-10^{-3},10^{-3}]$. Set $\phi_H(t)=H^{-1}\phi(t/H)$. The following estimate will suffice. Here $X$ need not be dyadic. For fixed $0<\eta<1/200$ put

```math
X^{2/3-\eta}\le U\le X^{2/3-\eta/2},\qquad
 H=X/U,\qquad L=U/H .
```

Define a finite signed measure and a test function on the real line by

```math
\nu=\sum_{X-U<n\le X+U}(\Lambda(n)-1)\delta_{n-X},\qquad
 f=\nu*\phi_H*\phi_H ,
```

where $\Lambda$ denotes the von Mangoldt function. The local estimate is

```math
\int_{\mathbb R}|\nu*\phi_H(t)|^2\,dt
                        \le (C_\phi\eta+o_{\eta,\phi}(1))U .        \tag{2}
```

The constant outside the little-oh is independent of $\eta$; the error tends to zero uniformly in this range of $U$ for each fixed $\eta$. We prove (2) in §§3–7.

Here is its application, with $X$ as in §1. In $[.32U,.44U]$ the set of $s$ with

```math
\{s^2/X\}\in[.12,.17]
```

has measure $\gg U$, by the change of variables $s^2/X$ whose range has length $\asymp L$ and whose derivative is $\asymp U/X$. Use the two arguments $t=-s,\ s-.02H$. By (2), on taking $\eta$ sufficiently small and then $X$ large, a set of such $s$ of measure $\gg U$ has

```math
|\nu*\phi_H(t)|<1/4
```

at both arguments. Indeed the two exceptional measures together are at most $32(C_\phi\eta+o(1))U$. At each argument the convolution of the unweighted points with $\phi_H$ is $1+O_\phi(1/H)$ by elementary summation. Prime powers of exponent at least two contribute $O_\phi(P^2/H)$ to the weighted convolution: each exponent gives $O(1)$ points since $H=o(\sqrt X)$. Hence each of the two intervals of radius $10^{-3}H$ contains $\gg H/P$ primes.

All pairs so obtained have $|u-s|\le .001H,\ |v-s+.02H|\le .001H$. In particular

```math
.018H\le u-v\le .022H,\qquad
 .10X<r<.19X,\qquad
                  0\le w<.013H
```

for large $X$, since $|uv-s^2|<.011X$ and $U^2/X=L=o(H)$. These inequalities give (1). Integrating the pair count over $s$ and observing that one pair is counted on length $O(H)$ gives $\gg UH/P^2=X/P^2$ pairs. Finally use $\gg_\eta P$ successive powers of two for $U$ in the stated range. The $u$-ranges are disjoint. This proves the theorem subject to (2).

## 3. Test function bounds

We record a rough-number upper bound to make the absolute constants in (2) transparent. In any interval of length $Y\ge X^{1/4}$, the number of integers without prime factors below $X^{.01}$ is $O(Y/P)$. Here is the elementary upper sieve. Let $D=X^{.009}$, sum over squarefree $d\le D$, and put

```math
G=\sum_d\frac1{\varphi(d)},\qquad
 y_d=\frac{\mu(d)}{G\varphi(d)},\qquad
 \lambda_d=d\sum_{d\mid j,\ j\le D}\mu(j/d)y_j ,
```

where j also is squarefree and $\mu$ is the Möbius function. Then $\lambda_1=1$, $|\lambda_d|\le d$, and $\sum_{d:\,h\mid d}\lambda_d/d=y_h$. Thus summing the square of $\sum_{d\mid n}\lambda_d$ bounds the desired count by

```math
Y\sum_{d,j}\frac{\lambda_d\lambda_j}{[d,j]}+O(D^4)
       =Y\sum_h \varphi(h)y_h^2+O(D^4)=Y/G+O(D^4).
```

We have $G\gg\log D$ by positive lower density of the squarefree integers (already $\sum_{n\ge2}n^{-2}<1$) and partial summation.

It follows that $f$ is supported on $[-2U,2U]$ and satisfies, for each fixed $i\ge0$,

```math
\|f^{(i)}\|_\infty\ll_{i,\phi}H^{-i}.             \tag{3}
```

Indeed $|\nu|$ on any interval of length $H$ is $O(H)$ by the sieve and the prime-power estimate. Most importantly, uniformly in real $\alpha,\beta$ and for every fixed $D>0$,

```math
\left|\int f(t)e(\alpha t^2+\beta t)\,dt\right|
                              \ll_{D,\phi} U P^{-D}.                 \tag{4}
```

We use [Matomäki, Shao, Tao and Teräväinen, Theorem 1.1(ii), (1.1) and (1.6)][MSTT]. With $X_0=X-U$ their estimate applies on $(X_0,X_0+2U]$, since $2U\ge X_0^{5/8+1/100}$ and $2U\le X_0^{1-1/100}$ for large $X$. Take the fixed filtered circle of degree two, a fixed exponential test, and no restriction to a subprogression. For

```math
\Lambda^\sharp(n)=
     \prod_{\ell<R}(1-1/\ell)^{-1}1_{\gcd(n,\prod_{\ell<R}\ell)=1},
 \qquad R=\exp((\log X_0)^{1/10})
```

(products over primes), the sum of $\Lambda-\Lambda^\sharp$ against any quadratic or linear phase on this interval is $O_D(UP^{-D})$. This applies to each translate in the convolution. It is important to subtract the model, not to assert cancellation of the prime phase without exceptions.

For completeness, on any subinterval of length at most $H$ inside the original interval the sum of $\Lambda^\sharp-1$ is $O_D(HP^{-D})$. Use inclusion-exclusion through $j=\lceil C_D\log P\rceil$ factors with the two consecutive Bonferroni truncations. The error in the main coefficient is at most a constant times $(\sum_{\ell<R}1/\ell)^j/j!$, and the rounding error is $O(R^{j+1})=X^{o(1)}$ before multiplying by the normalizer. By [Mertens][Mer] the sum is $O(\log P)$ and the normalizer $P^{O(1)}$. Take $C_D$ large. Partial summation against the smooth kernel proves the claimed error in (4), including the ends of the interval.

Below constants may depend on fixed $\eta,\phi$ and a requested log saving. All savings denoted by $P^{-D}$ hold for any fixed $D$, taking the auxiliary log powers sufficiently large.

## 4. A linear-factor sum and the bilinear reduction

**Type I.** For any coefficients $|a_m|\le1$,

```math
\sum_{m\le X^{.48}}a_m\sum_{n\ge1}f(mn-X)\ll_D UP^{-D}.           \tag{5}
```

Use Poisson summation in n. The zero frequency costs $O(P|\widehat f(0)|)$. For a dyadic range $M<m\le2M$ (now M is a summation scale), positive frequencies cost at most

```math
\frac1M\sum_{\ell\ge1}
                       \sum_{m\sim M}|\widehat f(\ell/m)|.
```

Negative frequencies are identical in cost. By (3) and repeated integration by parts we may cut at $J=X^{.005}M/H$ with power-saving error, also when $J<1$: use $|\widehat f(t)|\ll_j U(1+H|t|)^{-j}$ with j sufficiently large. For fixed $\ell$, the points $\ell/m$ have separation at least $\ell/(4M^2)$. Hence

```math
\sum_{m\sim M}|\widehat f(\ell/m)|^2
                    \ll (M^2/\ell+U)U.
```

Indeed, compare each value of $|\widehat f|^2$ with its mean on a disjoint interval of that length and charge the integral of the absolute derivative; use Plancherel and $\|t f(t)\|_2\ll U^{3/2}$. Thus by Cauchy the cost divided by U is

```math
\ll J/\sqrt M+\sqrt{JM/U}
        = X^{.005}\sqrt M/H+X^{.0025} M/\sqrt X ,
```

a power saving in the stated range. This proves (5).

**Type II.** Let $H X^{\eta/2}\le M\le 2\sqrt X$. For arbitrary $|a_m|,|b_n|\le1$ we claim

```math
\sum_{m\sim M,n\ge1}a_m b_n f(mn-X)\ll_D UP^{-D}.         \tag{6}
```

Write $I=(M,2M],\ N=X/M,\ A=M/H,\ B=N/H=U/M$, so $AB=L$ and both A and B exceed a fixed power of X. The argument works for complex functions satisfying (3)–(4) and the indicated support. Put $F(m,n)=1_{m\in I} f(mn-X)$. By two applications of Cauchy's inequality the fourth power of the sum is bounded by

```math
\begin{split}
 &\ll M^2 N B\,\mathcal R=XU\,O(\mathcal R),\\
 &\mathcal R=\sum_{m,n,h,j} F(m,n)\overline{F(m,n+j)}
                      \overline{F(m+h,n)}F(m+h,n+j).
 \end{split}                                                       \tag{7}
```

In detail, first sum the squares over m of the inner n-sums. Upon expansion there are $O(NB)$ pairs $n,n+j$, since $n\asymp N,\ |j|\le 4B$ when both entries are present. Apply Cauchy to those pairs and expand the square of the remaining m-sum. The resulting complete rectangle sum $\mathcal R$ is nonnegative. Every nonzero term has $|j|\le10B,\ |h|\le 20A$. We show $\mathcal R\ll_D ULP^{-D}$, which gives (6) because $XULU=U^4$.

Throughout the rectangle sum use the fixed bounds $|h|\le20A,\ |j|\le10B$. We may drop the requirement $m+h\in I$ with error $O(UL/H)$, since only $O(A)$ boundary choices of m are affected and the n-count at each is $O(B)$. Set

```math
G(x;a,b)=f(x)\overline{f(x+a)}\,\overline{f(x+b)} f(x+a+b).
```

The summand for $m\in I$ becomes, within $O(L/H)$,

```math
G(mn-X;mj,Xh/m).                                   \tag{8}
```

Indeed $h(n-X/m)$ and $hj$ are $O(L)$; apply (3). This error is supported where $|mn-X|\le2U$, and $L/H=U^3/X^2\le X^{-3\eta/2}$.

## 5. From integer rectangles to continuous ones

Uniformly in the indicated $h,j$ we have

```math
\sum_{m\in I\cap\mathbb Z,\,n\ge1}G(mn-X;mj,Xh/m)
    = \int_I\frac{dm}{m}\int_{\mathbb R}G(x;mj,Xh/m)\,dx
                            +O_D(UP^{-D}).                           \tag{9}
```

A separate rounding of the n-sum for each m would be inadequate. We give the averaging argument.

Choose $V=M/(L P^{D+3})$. This is larger than a fixed power of X since $H/L\ge X^{3\eta/2}$. Partition I into adjacent windows W of comparable lengths $\asymp V$. The needed elementary bound, for each integer $\ell\ge1$, is

```math
\frac1M\sum_W\left|\sum_{m\in W\cap\mathbb Z}e(\ell X/m)\right|
              \ll \sqrt{\ell X/M^3}+P/V .                            \tag{10}
```

Put $\lambda=\ell X/M^3,\ J=\lambda M=\ell X/M^2\ge1/4$. Here M grows at least as a fixed power of X, so the count of integer points in I is $O(M)$; in particular we can assume $\lambda<1/100$. On I the derivative of the phase varies monotonically over length $O(J)$ and its derivative is $\asymp\lambda$. Split where this first derivative is within $\sqrt\lambda$ of an integer. The close pieces contain $O((1+J)(1+\lambda^{-1/2}))$ integer points altogether. On each remaining piece, the sum on a subinterval where the derivative stays at least d away from every integer is $O(1/d)$: the successive phase increments are monotone and in one interval $[k+d,k+1-d]$, so telescoping with multiplier $1/(e(t)-1)$ gives the bound by its supremum and variation, discarding an end term.

Split each remaining piece at the midpoint of the two adjacent integer derivatives if necessary, so the distance is monotone. In order from the closer end, the first one or two window intersections cost $O(\lambda^{-1/2})$. The others have distances at least a constant times $i\lambda V$ after i whole windows, hence cost $O(P/(\lambda V))$ in total per piece. There are $O(J)$ pieces. Division by M proves (10).

Now let $m_0$ be the midpoint of W and write $n=\lfloor X/m\rfloor+r$. Freeze (8) on W to the periodic function

```math
\Phi_W(t)=\sum_{r\in\mathbb Z}
                G(m_0(r-t);m_0 j,Xh/m_0),\qquad t=\{X/m\}.
```

The error in the n-sum is $O(BP^{-D-3})$: only $O(B)$ indices with $|r-t|\ll B$ occur in either version, all corresponding to positive n, and the three arguments change by $O(UV/M)=O(HP^{-D-3})$. By (3),

```math
|\widehat\Phi_W(\ell)|\ll B(1+|\ell|/A)^{-3},
        \qquad
        \widehat\Phi_W(0)=\frac1{m_0}\int G(x;m_0j,Xh/m_0)\,dx .
```

Here the first transform is on the unit circle; differentiating three times costs $O(BA^3)$. Apply (10) to its nonzero modes before summing over $\ell$. Their total cost divided by $MB=U$ is

```math
\ll A^{3/2}\sqrt{X/M^3}+AP/V
      =\frac{U^{3/2}}{X}+\frac{U^3}{X^2}P^{D+4}.
```

This is a power saving. The constant mode times the window length gives the integral in (9) after unfreezing, with the same $O(UP^{-D-3})$ total variation cost as for freezing and an additional $O(U/V)$ from rounding window lengths. This proves (9).

## 6. Resonances of the shifts

Return to (7). We may now use (9) with its total error $O_D(ULP^{-D})$. The terms with $j=0$ cost $O(UA)$, negligible. Use the variable $a=mj$, retaining the sign of j, and put $g_a(x)=f(x)\overline{f(x+a)}$. The other shift becomes $Xhj/a$. By Plancherel for translations, the remaining expression is

```math
\int_{0<|a|\le20U}\frac{da}{|a|}
       \int_{\mathbb R}|\widehat g_a(\xi)|^2
                       K_a(\xi X/a)\,d\xi,\qquad
 K_a(\beta)=\sum_{|h|\le20A}\ \sum_{j\in J_a}e(-\beta hj),           \tag{11}
```

where $J_a$ is the integer interval given by $0<|j|\le10B,\ a/j\in I$. No assumption on two independent continuous shifts has been made.

For a desired saving $P^{-D}$ first discard $|a|<U/P^{D+3}$: use $|J_a|\ll |a|/M$ and $\|g_a\|_2^2\ll U$, giving $O(ULP^{-D-3})$. On the remaining range discard $|\xi|>P^{D+3}/H$. Indeed $\|g'_a\|_2^2\ll U/H^2$ so the discarded energy is $O(UP^{-2D-6})$ per a. Here and below the integral of $da/|a|$ in this remaining range is $O_D(\log P)$.

Take $F=2D+12$. By Dirichlet approximation, every $\beta$ has a reduced rational $c/d$ with

```math
1\le d\le L/P^F,\qquad
              |\beta-c/d|\le 2P^F/(dL).
```

If $d>P^F$, geometric summation gives

```math
|K_a(\beta)|\ll (1+A/d)(B+d\log(2d))
                         \ll_D LP^{-D-3}.
```

For the first bound sum $\min(CB,C/\|h\beta\|)$ over h, using distance to the nearest integer. In blocks of length at most $d/4$ the fractional parts are separated by $\gg1/d$, since $|\beta-c/d|\le 2/d^2$. The second bound uses $AB=L$ and the polynomial lower bounds for both A and B. This treats all these frequencies.

It remains to treat at most $P^{O_D(1)}$ rational numbers: $d\le P^F$, $|\beta|=|\xi X/a|\le P^{2D+6}$. For each the remaining frequencies lie in a band

```math
\xi=ca/(dX)+\nu',\qquad |\nu'|\ll P^F/U,
```

since $U/(XL)=1/U$. Set $f_c(x)=f(x)e(cx^2/(2dX))$. Exactly,

```math
\widehat g_a(ca/(dX)+\nu')
    =e(ca^2/(2dX))\int f_c(x)e(-\nu'x)\overline{f_c(x+a)}\,dx.
```

Holding $\nu'$ fixed, Plancherel in a and (4) give, for any $E>0$,

```math
\int_{\mathbb R}|\widehat g_a(ca/(dX)+\nu')|^2 da
             \le \|\widehat f_c\|_\infty^2\|f_c\|_2^2
             \ll_E U^3 P^{-E}.
```

Thus the band costs $O_E(LUP^{D+3+F-E})$ in (11), using $|K_a|\ll L$, $1/|a|\le P^{D+3}/U$ and the band width. Choose E large enough to sum over all the rationals. This proves the assertion about $\mathcal R$, and hence (6) with arbitrarily large log saving.

## 7. The one residual factorization

We finish by showing

```math
\left|\sum_{p\ {\rm prime}} f(p-X)\right|
                         \le (C_\phi\eta+o_{\eta,\phi}(1))U/P.        \tag{12}
```

Take $z=X^{1/(\log P)^2}$, $Y=X^{1/3+2\eta}$, $Z=X^{2/3-2\eta}$. For $t\ge2$ write $P^-(t)$ for the smallest prime factor of an integer t, and set $P^-(1)=+\infty$. For positive m and real w put

```math
S(m,w)=\sum_{P^-(n)\ge w}f(mn-X).
```

Because $X-2U>2\sqrt X$ for large X and $X+2U<4X$, the left sum in (12) before absolute values equals $S(1,2\sqrt X)$. Use the exact relation

```math
S(m,w)=S(m,z)-\sum_{z\le p<w}S(mp,p)
                           \qquad(w\ge z),                          \tag{13}
```

by taking the least prime factor. Expand recursively, stopping a branch when its product first reaches $Y$. All products m reached are squarefree products of strictly decreasing primes at least z (the new residual n can still be divisible by the last prime). Thus the history is determined by m and there is no cost for the number of levels. There are three types of terms.

**Small-sieved terms.** These are $S(m,z)$ with $m<Y$, signed or absent. Expand the residual sieve through $j=\lceil 100\log P\rceil$ factors. Each resulting variable $md$ with d formed from primes below z occurs at most once since m has none of these primes. For large X it is at most $Y z^{j+1}<X^{.48}$, so (5) applies. For the error take absolute values, using (3) and bounding the Bonferroni error by the next elementary symmetric sum. It costs at most a constant times

```math
U\left(\sum_{m<Y}\frac1m\right)
         \frac{(\sum_{\ell<z,\ \ell\ {\rm prime}}1/\ell)^{j+1}}{(j+1)!}
                           +Yz^{j+1}.
```

This is $o(U/P)$ by [Mertens][Mer], since the prime sum is at most $2\log P$ for large X.

**Bilinear stops.** For $Y\le m\le Z$ the coefficients of the stopped terms are bounded by one and the only comparison with n is $P^-(n)\ge P^-(m)$. Separate this by finite Fourier expansion of the indicator of a nonnegative difference on the range in question. For example, $1\le m,n\le2X$ and $n>1$; use a cyclic group of order $>8X$ and $O(X)$, and the indicator of its first half starting at zero. The sum of the absolute values of its normalized Fourier coefficients is $O(P)$ by geometric summation. Split at $m=\sqrt X$, using dyadic ranges of m below, and of n above, that split. For the latter part use $n\le 2\sqrt X$. The smaller-scale variable in either case is at least $Y/2$, so its dyadic scale is at least $Y/4\ge H X^{\eta/2}$. Inequalities on individual variables can be included in their coefficients. Thus (6) treats this whole part at cost $o(U/P)$.

**Overshoots.** If $mp>Z$ with $m<Y$ in the last application of (13), then $p>Z/Y=X^{1/3-4\eta}$. The previous m is not 1 since $p<2\sqrt X<Z$. All its primes exceed p, so m is itself prime: two such factors already exceed Y. We have $p<m<Y$, and the remaining n is at most $2X/Z=2Y$, greater than one since $mp<Y^2=o(X)$, with every prime factor at least p. Thus n too is prime. The only terms not yet handled involve three primes near $X^{1/3}$.

Fix p in $(X^{1/3-4\eta},X^{1/3+2\eta})$. The integer $mn$ lies in an interval of length $4U/p\ge X^{1/4}$, has no prime factor below $X^{.01}$, and gives at most two ordered pairs. The elementary sieve of §3 gives $O(U/(pP))$ possibilities, with an absolute constant. By (3) the total cost is therefore bounded by

```math
\ll_\phi \frac U P\left(\log\frac{1/3+2\eta}{1/3-4\eta}
                                   +O(1/P)\right)
                \ll_\phi \frac U P\left(\eta+1/P\right)
```

by [Mertens][Mer]. This proves (12) with the asserted uniform constant.

Finally $\int|\nu*\phi_H|^2=\int f\,d\nu$. Replacing $\log p$ by P on the support of f costs $O_\phi(U^2/X)$, and the powers of primes with exponent at least two cost $O_\phi(\sqrt X P^2)=o(U)$. The sum of f on the translated integer lattice is $o(U)$ by (5) with just $m=1$. The endpoints in $\nu$ differ from the full support of f by intervals of total length $O(H)$, costing $O_\phi(HP)=o(U)$. Substituting (12) gives (2), completing the proof. $\square$

[BE]: https://www.renyi.hu/~p_erdos/1974-24.pdf#page=5
[FC]: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/470.lean
[AHMP]: https://arxiv.org/pdf/1802.07178#page=1
[Me]: https://doi.org/10.1016/j.jnt.2014.07.024
[MSTT]: https://arxiv.org/pdf/2204.03754#page=3
[Mer]: https://arxiv.org/pdf/math/0504289#page=3
