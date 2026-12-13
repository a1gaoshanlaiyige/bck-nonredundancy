# Sieving the multipliers in a long prime chain
## An unconditional upper bound for the height of a Pratt tree

*Research manuscript, 13 December 2026. Not externally refereed. No priority claim.*

> **导读**　从素数 $p$ 反复走到 $p-1$ 的素因子，最长能走几步？本文在不假设等差数列中素数分布新结果的前提下，把几乎处处的高度上界从对数的 $0.9503$ 次改进到 $0.8642$ 次。办法是对一整条链筛一次，随后在一个辅助剩余类空间里逐步筛掉乘子。每一步无论前面留下了什么，仍只需避开每个小素数的一类。这个估计也控制 Carmichael 函数的迭代次数，但距离猜测的双对数尺度仍然很远。

### 1. The bounds

For primes let $q\prec p$ mean $q\mid p-1$. A descending path from $p$ is
$p=p_0\succ p_1\succ\cdots\succ p_h$; its length is $h$. The height $H(p)$ counts **vertices** on a longest such path. Write $\lambda$ for Carmichael's function (the exponent of the group of units), $\varphi$ for Euler's function, and $\mathcal L(n)$ for the number of applications of $\lambda$ required to reach $1$. Both maps fix $1$.

Put
$$
 2\eta_*e^{1+\eta_*}=1,\qquad a_*=\frac1{1+\eta_*}
       =0.86416609\ldots,\qquad L=\log X,\quad T=\log L .
$$
Here $\eta_*>0$, all logarithms are natural, and $X$ is sufficiently large.

**Theorem 1.** Outside $O((X/L)\exp(-cT^{1.01}))$ primes $p\le X$,
$$
 H(p)\ll L^{a_*}T^{0.7}.
 \tag{1}
$$
Outside $O(X\exp(-cT^{1.01}))$ positive integers $n\le X$,
$$
 \mathcal L(n)\ll L^{a_*}T^{0.7}.
 \tag{2}
$$
In both statements $c>0$ is an absolute constant. In particular the respective bounds with $\ll L^{a_*}T^{0.7}$ replaced by $\le L^{0.8642}$ hold with density one.

In fact, for a suitable absolute $C$, take
$$
 K=\left\lceil C L^{a_*}T^{-2.3}\right\rceil,\qquad
 Y=\exp(C L^{a_*}T^{0.7}).
 \tag{3}
$$
For the same typical integers $n$, after **any** word of length at least $K$ in $\varphi,\lambda$, all prime factors of its value are at most $Y$. This smoothness conclusion is not a bound of order (2) for the time to reach $1$ under $\varphi$.

**Background.** [Ford, Konyagin and Luca, Theorem 4](https://arxiv.org/pdf/0904.0473#page=5) give the exponent $0.9503$ for $H$, and [Harland, Corollary 4](https://arxiv.org/pdf/1203.4791#page=3) gives it for $\mathcal L$. We use the descending envelopes of [Ford, Konyagin and Luca, §5](https://arxiv.org/pdf/0904.0473#page=16), including their critical equation for $\eta$. The change is in the range of the sieve and the average of the singular series. Rather than partitioning the multipliers into boxes and estimating their singular series on each one, we impose the whole set of suffix conditions by a monotone exponential tilt. With this weight, a single auxiliary bottom residue permits us to average one multiplier at a time, even for chains almost as long as the logarithm of the bottom prime. We include the sieve argument with its dependence on the dimension. No hypothesis on primes in progressions is used.

### 2. An auxiliary residue

Write $z=L^{10}$, $P=\prod_{p\le z}p$, $W=\varphi(P)/P\asymp T^{-1}$ by Mertens' product theorem. Use the order from the **bottom** up:
$$
 f_0(n)=n,\qquad f_i(n)=m_i f_{i-1}(n)+1\quad(1\le i\le k),\qquad m_i\ge2 .
$$
Set $N=k+1$. Let $\xi(p)$ count residues $n\bmod p$ on which some $f_i$ vanishes, and put
$$
 S_z(\boldsymbol m)=\prod_{p\le z}\frac{1-\xi(p)/p}{(1-1/p)^N}.
$$
This definition permits vanishing local factors. Fix $\tau=0.01$.

**Lemma 2.** For any fixed $C_0$ and $0<\rho_i\le C_0 T^{-3-\tau}$,
$$
 \sum_{m_1,\ldots,m_k\ge2} S_z(\boldsymbol m)
                  \prod_{i=1}^k m_i^{-1-\rho_i}
       \le \exp(o(k/T))\prod_{i=1}^k \rho_i^{-1},
 \tag{4}
$$
uniformly in $k$ and these parameters.

*Proof.* Given one arbitrary forbidden residue $b_p$ for each $p\le z$, use a star to restrict $m$ to avoiding them. Uniformly for $0<\rho\le C_0 T^{-3-\tau}$,
$$
 \sum_{m\ge2}^{*} m^{-1-\rho}\le\frac W\rho(1+o(1/T)).
 \tag{5}
$$
Indeed, for $H\ge H_0=\exp(T(\log T)^2)$ use inclusion-exclusion through the even order $r=2\lceil100\log T\rceil$. By the Chinese remainder theorem the number up to $H$ is at most
$$
 H\left(W+\sum_{j>r}\frac{(\sum_{p\le z}1/p)^j}{j!}\right)+O(z^{r+1})
     \le H(W+O(T^{-10})).
$$
Here $\sum_{p\le z}1/p=\log T+O(1)$ and $\log z=10T$. Partial summation above $H_0$, dropping the nonpositive lower boundary term, costs at most $(1+\rho)(W+O(T^{-10}))/\rho$. Below $H_0$ the trivial cost $O(T(\log T)^2)$ is $o(W/(\rho T))$.

Exactly, with $n$ uniform modulo $P$,
$$
 S_z(\boldsymbol m)=
   \mathbb E_n \prod_{i=0}^k \frac{\mathbf 1_{(f_i(n),P)=1}}{W}.
 \tag{6}
$$
In (4) first sum over $m_k$. Whenever the preceding factors survive, $f_{k-1}(n)$ is a unit at every $p\le z$, so the last indicator excludes precisely one class for each $p$. Apply (5) and continue backwards. The initial factor has expectation $1$. This gives (4). The auxiliary residue in (6) is not the actual prime at the bottom: we never require a real interval to contain a full period modulo $P$. $\square$

### 3. A sieve in growing dimension

In this section suppose
$$
 T^{2+\tau}\le k,\qquad k/u\le C_1 T^{-3-\tau},\qquad
 u\le L,\qquad M=\prod_i m_i\le Xe^{-u},\qquad Z=X/M
 \tag{7}
$$
for fixed $C_1$. We claim that the number of integers $e^u<n\le Z$ with all $f_i(n)$ prime is at most
$$
 Z\left\{ S_z(\boldsymbol m)\left(\frac{2k}{eu}\right)^k
                \exp(o(k/T))+\exp(-16kT)\right\}.
 \tag{8}
$$
All small-oh terms are uniform. The factor $2$ is the sieve loss; the $e$ in the denominator is important.

Write $f_i(n)=A_i n+B_i$. Here $1\le A_i\le M$ and $0\le B_i<A_i$, since $B_i/A_i=\sum_{j=1}^i A_j^{-1}<1$. If $(A_i,B_i)>1$ there are no solutions, since $f_i(n)>A_i$. Otherwise $\xi(p)\le N$; any $\xi(p)=p$ again excludes all solutions, as $p\le N<e^u$. We may thus suppose $1\le \xi(p)<p$. The determinant product
$$
 \Delta=\prod_i A_i \prod_{i<j}|A_iB_j-A_jB_i|
$$
is nonzero by strict increase of the ratios and satisfies $\log\Delta\ll N^2 L\ll L^3$. For $p\nmid\Delta$, $\xi(p)=N$. Consequently the full singular product $S$ converges and
$$
 S\le S_z\exp(O(L^{-6})),\qquad
 \sum_p (N-\xi(p))\frac{\log p}{p}\ll NT.
 \tag{9}
$$
For the first bound, ordinary primes beyond $z$ have factor at most $1$ by Bernoulli's inequality; the others cost $O(N\log\Delta/z)$ in the logarithm. For the second use Mertens' estimate up to $z$, and the same determinant bound beyond it.

Take $D=\exp(u/2-10NT)$. Define, on squarefree integers,
$$
 g(d)=\prod_{p\mid d}\frac{\xi(p)}p,\quad
 b(d)=\prod_{p\mid d}\frac{\xi(p)}{p-\xi(p)},\quad
 G=\sum_{d\le D} b(d).
$$
In this paragraph all sieve indices are squarefree. Define coefficients $\ell_d$ for $d\le D$ by
$$
 \sum_{\substack{d\le D\\ r\mid d}}\ell_d g(d)=\mu(r)b(r)/G,\qquad r\le D .
$$
Divisibility inversion gives $\ell_1=1$ and
$$
 |\ell_d|=\frac{b(d)}{g(d)G}
    \sum_{\substack{t\le D/d\\(t,d)=1}} b(t)\le1,
$$
since $b(d)/g(d)=\sum_{r\mid d} b(r)$ and all the different $rt$ are included in $G$. For a solution, $\sum_{d\le D,\ d\mid\prod f_i(n)}\ell_d=1$. Sum its square over all positive integers up to $Z$. The main term is $Z/G$ by
$g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}b(r)^{-1}$.
The error, by counting residues, is at most
$$
 \left(\sum_{d\le D}N^{\omega(d)}\right)^2
 \le D^2(1+\log D)^{2N}
 \le Z\exp(-16NT).
$$
The middle inequality follows by summing the ordinary $N$-fold divisor function, bounding all but one coordinate by harmonic sums.

It remains to get the exponential constant in $G$ without requiring that a fixed-dimension asymptotic be uniform. For $0<s\le 1/T$ set
$$
 F(s)=\prod_p(1+b(p)p^{-s}).
$$
At $s=0$ the quotient $F(s)/\zeta(1+s)^N$ has limiting value $1/S$. Indeed its logarithmic derivative, for $s>0$, is
$$
 \sum_p\left(\frac{N}{p^{1+s}-1}
       -\frac{\xi(p)}{(p-\xi(p))p^s+\xi(p)}\right)\log p .
$$
The terms in parentheses are $O(N/p)$ for $p\le2N$, and $O((N-\xi(p))/p+N^2/p^2)$ otherwise. Their weighted sum in absolute value is $O(NT)$ by (9), justifying passage to zero termwise for the quotient as well. Thus
$$
 \log F(s)=N\log(1/s)-\log S+O(sNT).
$$
Under the law on squarefree $d$ proportional to $b(d)d^{-s}$, the mean of $\log d$ is $N/s+O(NT)$, by the same derivative and the simple pole of zeta. Its variance is $O(N/s^2)$: divisibility by the primes is independent, the individual inclusion probabilities are at most $N/p$ for $p\le 2N$ and $2N/p^{1+s}$ otherwise, and $\sum_{p\le 2N}(\log p)^2/p\ll T^2\le s^{-2}$ while $\sum_p(\log p)^2/p^{1+s}\ll s^{-2}$ by partial summation.

Take $\epsilon=T^{-1-\tau/4}$ and $s=(1+\epsilon)N/\log D$. By (7),
$NT/u=o(\epsilon)$ and $N\epsilon^2\ge T^{\tau/2}$. Chebyshev's inequality puts at least half the mass at
$(1-3\epsilon)\log D\le\log d\le\log D$. Hence
$$
 G\ge\tfrac12 F(s)D^{(1-3\epsilon)s},\qquad
 G^{-1}\le S\left(\frac{2N}{eu}\right)^N\exp(o(N/T)).
$$
Here the losses in the logarithm are $O(1+N\epsilon+N^2T/u)=o(N/T)$. Replacing $N$ by $k$ in the last power costs at most $O(T)$ in the logarithm. Together with (9) this proves (8).

### 4. The first crossing

Define
$$
 \eta=\eta_*-1/T,\quad a_T=\frac1{1+\eta},\quad
 l=\lceil T^{2+\tau}\rceil,\quad
 r=\left\lfloor (L/T^{5+2\tau})^{a_T}\right\rfloor,\quad
 u_i=\frac L{(i+1)^\eta},\quad k_i=i l\qquad(0\le i\le r).
$$
In particular $r l/u_r\ll T^{-3-\tau}$. If a path starting at a prime at most $X$ first violates $p_{k_i}\le e^{u_i}$ at $i=j$, put $k=k_j$, $u=u_j$, and $h_s=(p_{s-1}-1)/p_s$ for $1\le s\le k$. These are integers at least two, since every $p_s$ is odd. Then
$$
 \sum_{s=k_i+1}^k \log h_s\le u_i-u,\qquad 0\le i<j .
 \tag{10}
$$
In particular the reversed multipliers $m_i=h_{k+1-i}$ satisfy (7). Taking $n=p_k$ counts this path in (8).

For $0\le i<j$ write $d_i=u_i-u_{i+1}$ and $\beta_i=l/d_i$. The $\beta_i$ increase, and
$\beta_{j-1}\le l(j+1)/(\eta u)\ll k/u$ by convexity. Multiply the suffix bounds (10) by $\beta_i-\beta_{i-1}$, with $\beta_{-1}=0$, and add. We obtain
$$
 \sum_{i<j}\beta_i\sum_{s=k_i+1}^{k_{i+1}}\log h_s
        \le\sum_{i<j}\beta_i d_i=k.
$$
Thus on these tuples we may majorize $1/M$ by $e^k\prod m_s^{-1-\rho_s}$, giving $\rho_s$ the weight $\beta_i$ of the block containing the corresponding $h_{k+1-s}$. Dropping all restrictions and applying (4) gives
$$
 \sum_{\text{(10)}} \frac{S_z(\boldsymbol m)}M
  \le \exp(k+o(k/T))\prod_{i<j}(d_i/l)^l .
 \tag{11}
$$
The product includes no further loss at the first few blocks. In fact $d_i\le\eta L/(i+1)^{1+\eta}$, and $\log(j!)\ge j\log j-j+1\ge j\log(j+1)-j$. Hence
$$
 \prod_{i<j}(d_i/l)^l
   \le(\eta L/l)^k (j!)^{-(1+\eta)l}
   \le\left(\frac{\eta e^{1+\eta}u}{k}\right)^k .
$$
For the error term of (8) the trivial bound $\sum_{M\le X} 1/M\le(1+L)^k$, counted with ordered multiplier tuples, suffices. Thus the number of first-crossing paths at $j$ is at most
$$
 X\left((2\eta e^{1+\eta})^k\exp(o(k/T))+e^{-10kT}\right).
$$
Since $2\eta e^{1+\eta}\le e^{-1/T}$, summing geometrically in $j$ gives
$O((X/L)\exp(-cT^{1+\tau}))$. The factor $L$ is absorbed because $l/T\ge T^{1+\tau}$.

For every remaining root, a path ending above $e^{u_r}$ has length less than $r l$. We have $L^{a_T-a_*}=O(1)$, and consequently
$$
 \begin{split}
 u_r&\ll L^{a_*}T^{(5+2\tau)(1-a_*)},\\
 r l&\ll L^{a_*}T^{2+\tau-(5+2\tau)a_*}.
 \end{split}
$$
The powers of $T$ are respectively less than $0.7$ and $-2.3$. In particular there is no path of length $K$ ending above $Y$ in (3). Once at or below $Y$, every step except possibly the very last one reduces the prime by at least a factor two. This proves (1).

### 5. Integers, power edges and the last small factors

Use (3), increasing the absolute $C$ if needed. First exclude integers $n\le X$ divisible by a prime $p>Y$ having a path of length $K$ ending above $Y$. To see the proportion lost, sum reciprocals over dyadic intervals $(Z/2,Z]$ with $Y<Z\le X$. The cutoffs (3) with $Z$ in place of $X$ are no larger than the global ones, and $\log\log Z\gg T$. The preceding result applied at $Z$ therefore gives total cost $O(\exp(-c'T^{1+\tau}))$, even allowing $O(L)$ intervals.

We can also exclude every occurrence of a prime power $q^b>Y$, $b\ge2$, dividing $n$ or $p_i-1$ for some path from $p_0\mid n$ with $0\le i<K$. Indeed
$$
 \sum_{q^b>Y,\ b\ge2,\ q^b\le X}\frac1{q^b}\ll L Y^{-1/2},
 \qquad
 \sum_{\substack{p\le X\\p\equiv1\bmod m}}\frac1p
          \le\frac{1+L}{m}.
 \tag{12}
$$
For the first, sum over integer bases above $Y^{1/b}$ by integral comparison, then over $b\le L/\log 2$. For the second, drop primality. Starting at $q^b$, apply the second inequality towards the root and use divisibility by that root for the integer count. The total proportion is at most $\exp(O(KT))Y^{-1/2}$, negligible by (3).

Finally exclude a prime $q>Y$ occurring twice in the first $K+1$ levels of the forest rooted at the distinct prime divisors of $n$. Count two paths to $q$ with distinct first branches below their fork, taking the integer $n$ itself as a possible formal fork above level zero. Neither path is a proper prefix of the other. For given lengths, use (12) on the two arms above $q$, stopping at the two distinct primes $a,b$ immediately below the fork. Their reciprocal weights cost together at most $(1+L)^{2K}/q^2$, allowing either arm to have no upward step. At the fork we have modulus $ab$, either for direct divisibility of $n$ or in a single application of (12) to the fork prime. Continue up the common trunk using (12). Summing over lengths and $q>Y$ costs at most $\exp(O(KT))/Y$. This last exclusion is used for arbitrary words, not for the pure Carmichael bound.

For a remaining integer, the primes above $Y$ in every successive iterate under either map are squarefree there and are precisely the corresponding forest generation. This follows by induction: distinct parents cannot send the same such prime to that generation, the individual $p-1$ have no such squares, the smaller primes cannot contribute, and both maps include the factors of $p-1$ while $\lambda\mid\varphi$. This proves the assertion about words.

For $\lambda$ alone keep an additional invariant: each prime-power component is either a prime above $Y$ or at most $Y$. This is initially true and persists because $\lambda$ of a product of distinct prime-power components is the least common multiple of their separate values. For a large prime the required assertion about its predecessor holds by (12), and a smaller component does not grow. Thus at time $K$ every component is at most $Y$. The function $\lambda$ preserves least common multiples, by the prime-power formula and divisibility along increasing powers of a prime. Any single number up to $Y$ reaches $1$ in at most $2+(\log Y)/\log 2$ applications: after the first step its value is even or $1$, and each even step at least halves it. The same bound holds for a least common multiple of such numbers. This proves (2). $\square$

### 6. What the argument does not give

The height conjecture concerns a constant times $\log\log p$, not a power of $\log p$. Even with perfect control of (4), the first crossing here spends the whole prime-tuple sieve at the scale of the *bottom* variable. Both this loss and the factor two in (8) remain. In particular this proof does not remove the distributional input from the moving-floor path asymptotics in [Tight links in Pratt trees](tight-links-in-pratt-trees.md).
