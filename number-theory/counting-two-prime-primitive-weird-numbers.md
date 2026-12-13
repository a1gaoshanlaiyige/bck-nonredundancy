# Counting primitive weird numbers with two odd primes to the first power

> **导读**　两枚奇素数各一次的怪数，在 N 以内有 N 的立方根除以 log N 这个量级。这里不只是给下界：不能把过剩量凑成约数和，迫使一长段等差剩余同时留在一个短弧中。这个限制给两个彼此补偿的窗口，极短的那端还需沿曲线筛去合数。结论不是全体原始怪数的总数上界。本文为研究稿，未经同行评议。

Let $W(N)$ count weird numbers $2^kpq\le N$, with $k\ge1$ and $p<q$ odd primes. As in [the existence paper][E], weird means abundant but not a sum of distinct proper divisors. Write $M=2^{k+1}-1$.

**Theorem.** We have

```math
W(N)\asymp \frac{N^{1/3}}{\log N}.           \tag{1}
```

All the numbers counted are primitive weird. In a fixed layer k, for every fixed $0<\delta<1$, the number with $p\ge(1+\delta)M$, without an upper cutoff on $2^kpq$, is

```math
\asymp_\delta M/\log M.                  \tag{2}
```

We do not assert (2) for the full layer without the restriction on p. Nor is (1) an upper bound for primitive weird numbers of arbitrary shape.

The lower bounds follow from [E, §§1–2][E]. Its primes both satisfy $p,q\sim2M$; take M in a fixed range comparable to $N^{1/3}$, sufficiently far below $N^{1/3}$ to give $2^kpq\le N$. Such a layer exists for all large N. The proof of the upper bounds is independent of the lower bounds.

## 1. A whole interval of forbidden residues

In this family see also [Melfi][Me]. Bounds on the excess have been the subject of separate investigations, including the two recent preprint listings [A][A] and [B][B]. Rather than rely on any excess theorem we give all the geometric restrictions we use.

Necessarily $M<p<2M$. If $p\le M$, then the excess of $2^kp$ is $M-p$, a sum of powers of two through $2^k$, possibly empty. The complementary proper divisors therefore represent $2^kp$, and multiplying them by q would represent the full number. If $p\ge2M+1$, then

```math
\Delta=M(p+1)-(p-M)q
```

is negative already at $q=p$, and strictly decreasing. Thus the maximal proper divisors obtained by cancelling p or q are deficient. So is $2^{k-1}pq$: its excess $(M-1)(1+p+q)/2-pq$ is negative for $p,q>M$, by checking at $p=q=M$ and using monotonicity. Hence all proper divisors are deficient.

Set

```math
d=p-M,\qquad Q(d)=\frac{M(p+1)}d=M+\frac{M(M+1)}d,\qquad
 t=\left\lfloor\frac{\Delta}{q}\right\rfloor.
```

As $0<\Delta<Mp$, we have $0\le t<M$. For every integer $0\le c\le t$, if $\Delta-cq$ had a residue modulo p in $[0,M]$, we could write $\Delta=a+bp+cq$ with all coefficients in $[0,M]$ integers. This would represent the excess and thus the number. Consequently

```math
-(d+c)q\bmod p\in\{1,\ldots,d-1\}
                       \qquad(0\le c\le t),                        \tag{3}
```

since $\Delta=M(p+1)-dq$.

If $t\ge1$ write $q=\ell p+r$, where r has least absolute value. The consecutive residues of (3), regarded as integers, have differences equal to $-r$ because $d<p/2$. Thus

```math
0<t|r|<d,\qquad t<d.                         \tag{4}
```

In particular for real $0\le c\le t$ the straight line of these residues still lies strictly between 0 and d, with equation $-(d+c)r+hp$ for one fixed integer h. This also gives

```math
t\ll \ell+\sqrt d .                     \tag{5}
```

Indeed set $x=\Delta/q$ and $a=M-\ell d$. The exact identity

```math
a=\ell x+\frac{(d+x)r-M}{p}
```

gives $|a-\ell x|<|r|+1$, since $d+x<2d<p$. If $t>\ell+|r|+1$ then $0<a<(\ell+1)t$. At $c=a/(\ell+1)$, we have $d+c=p/(\ell+1)>d$, and the line is an integral multiple of this last quantity. It cannot lie strictly between 0 and d. Thus $t\le\ell+|r|+1$, which implies (5) by (4).

In both cases $t\ge1$ and $t=0$,

```math
Q(d)/2<q\le Q(d),\qquad
                  Q(d)-q=\frac{xq}{d},\quad x=\Delta/q .            \tag{6}
```

For $t=0$ there are $O(M/d)$ possible q at each p even without a primality test. Indeed $j=\lfloor\Delta/p\rfloor<q/p\ll M/d$; for each j the inequalities $M<\Delta-jp<p$ specify an open interval of length one in q.

## 2. Two windows with complementary widths

Split $D\le d<2D$ dyadically and put $A=M/D\ge1$. We will show that this bin contains

```math
\begin{cases}
         O(M\log M)&\text{always},\\
         O(M/\log M)&\text{if }D\ge M^{.98}
      \end{cases}                                                   \tag{7}
```

pairs. For $t=0$ the crude observation after (6) suffices, in the second case also bounding the prime count for p by $O(D/\log M)$ by the elementary sieve in [E, §3][E]. More generally we use there the same sieve with a rescaled parameter to count primes of size at least M in any interval of length $Y\ge M^{.09}$ lying above $M/2$, obtaining $O(Y/\log M)$. For example take the sieve parameter there to be $M^{.32}$.

For $T\le t<2T$ with $T\ge1$ dyadic we have $O(A)$ choices of integer $\ell\asymp A$ by (6). For each, (4) and (6) give

```math
|q-\ell p|\ll D/T,\qquad |Q(d)-q|\ll A^2T,\qquad
                        |Q(d)-\ell p|\ll A^2T+D/T .
```

Since the derivative of $Q(d)-\ell(M+d)$ has absolute value at least $A^2/4$ in our bin, d lies in an interval of length $O(V)$; for each d, q lies in an interval of length $O(Z)$, where

```math
V=T+D/(A^2T),\qquad Z=\min(A^2T,D/T).
```

We have $V\ge1,\ Z\ge1/2$ by (4), and $VZ\le 2D$. Thus the number at fixed $D,T,\ell$ is $O(D)$, proving the crude bound in (7) after summation.

Henceforth $D\ge M^{.98}$, so $A\le M^{.02}$. When $T\ge M^{.1}$, (5) gives $T\ll\sqrt D$, so both V and Z are $\gg M^{.1}$. The prime upper sieve applied to p, then q, bounds the number for these fixed parameters by $O(D/\log^2 M)$. We can use containing intervals of the indicated lengths even when the admissible intervals are smaller.

It remains to get the same bound when $1\le T<M^{.1}$. In this range

```math
V\asymp D/(A^2T)\gg M^{.84},\qquad Z=A^2T.
```

There are $O(Z)$ possible h with $q=\lfloor Q(d)\rfloor-h$. The interval for d has length $O(V)$ independently of h. It suffices to obtain $O(V/\log^2 M)$ per h.

## 3. Sieving along the moving boundary

Let I be the indicated interval for d truncated to $[D,2D)$. Uniformly for positive integers $u,v\le M^{.01}$ we have

```math
\#\{d\in I\cap\mathbb Z:\ u\mid M+d,\ v\mid\lfloor Q(d)\rfloor-h\}
           =\frac{|I|}{uv}+O(VM^{-.003}).                          \tag{8}
```

Here $|I|$ denotes length. No coprimality between the moduli is needed.

Indeed set $d=uj-M$. It suffices to check that the fractional parts of $Q(uj-M)/v$ are well distributed in the interval of length $1/v$ beginning at $(h\bmod v)/v$. For any frequency $1\le b\le M^{.01}$, the real phase $bQ(uj-M)/v$ has positive second derivative comparable to

```math
\lambda=\frac{b u^2 M^2}{v D^3},\qquad
                    M^{-1.01}\le\lambda\le M^{-.91}.
```

The exponential sum over j is $O(V\sqrt\lambda+1/\sqrt\lambda)=O(VM^{-.30})$. To see this, the first derivative is monotone and crosses $O(1+V\lambda)$ integers. Split into neighborhoods of the integers in derivative space of radius $\sqrt\lambda$ and the intervening parts. Each close piece contains $O(1/\sqrt\lambda)$ points; each remaining piece costs $O(1/\sqrt\lambda)$ by the elementary telescoping test given in [E, §5][E].

For precision, majorize and minorize the interval indicator on the circle by first enlarging or shrinking both ends by $M^{-.003}$, then convolving with a smooth nonnegative kernel of integral one supported in that radius. Use the full or empty set if needed. The means change by $O(M^{-.003})$ and the absolute Fourier coefficients are $O((1+|b|M^{-.003})^{-3})$, by scaling a fixed smooth kernel. Beyond $M^{.01}$ their sum is $O(M^{-.011})$. Below this use the preceding exponential sum bound. Together with the $O(1)$ error in the count of j this proves (8).

Apply two copies of the elementary upper sieve in [E, §3][E], with its weight cutoff now $D_0=M^{.0002}$. More explicitly, for squarefree $a\le D_0$, the coefficients $\lambda_a$ there satisfy $\lambda_1=1,\ |\lambda_a|\le a$, and

```math
\sum_{a,b\le D_0}\frac{\lambda_a\lambda_b}{[a,b]}
                 \ll \frac1{\log M}
```

with zero coefficients on nonsquarefree indices. Sum over d the product of squares

```math
\left(\sum_{a\mid M+d}\lambda_a\right)^2
 \left(\sum_{b\mid\lfloor Q(d)\rfloor-h}\lambda_b\right)^2.
```

The simultaneous prime pairs contribute one apiece, since the required primes exceed M. On expanding, the two lcm moduli are at most $D_0^2$. Thus (8) gives a bound

```math
O\left(\frac{V}{\log^2 M}+D_0^8VM^{-.003}\right)
                      =O(V/\log^2 M).
```

Multiplying by $O(Z)$, we have proved the desired estimate $O(D/\log^2 M)$ also for small T. Summing over the $O(A)$ possible $\ell$ and $O(\log M)$ dyadic T proves (7).

## 4. The role of the size cutoff

The estimate (2) follows at once from (7), since in that case there are $O_\delta(1)$ possible bins. To get (1), note that $2^kpq\asymp M^4/D$ by (6), so

```math
M\ll N^{1/3},\qquad D\gg M^4/N.
```

For $M\le N^{1/3-.001}$, summing the first bound of (7) over all D and these layers costs $O(N^{1/3-.001}\log^2 N)$. For the remaining layers $D\gg M^{4-1/(1/3-.001)}$, hence $D\ge M^{.98}$ for N large. Their bin count per layer is $O(1+\log^+(N/M^3))$. Thus their total cost is at most a constant times

```math
\frac1{\log N}
              \sum_{k:\,M\ll N^{1/3}} M(1+\log^+(N/M^3))
                        \ll N^{1/3}/\log N
```

by geometric summation. This proves (1). $\square$

[E]: primitive-weird-numbers-in-every-large-dyadic-layer.md
[Me]: https://doi.org/10.1016/j.jnt.2014.07.024
[A]: https://aixiv.online/abs/2612.00311
[B]: https://aixiv.online/abs/2612.01040
