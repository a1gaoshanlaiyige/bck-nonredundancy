# Two thirds for the height of a Pratt tree
## Moments of the ancestors in one logarithmic band

*Research manuscript, 13 December 2026. Not externally refereed. No priority claim.*

> **导读**　几乎所有素数的 Pratt 树高度，在不假设素数分布新结果的条件下，至多是对数的 $2/3+o(1)$ 次。办法是把前一篇的单链筛改成对同一个小素数的许多条上行链一起筛。窄带内的一个大素数不能有两个带内的前驱素因子，所以这些链只会分叉，不会重新合并。这样就能按带选择不同的矩阶，让稀有事件反向传播。本文同时给出尾界和 Carmichael 迭代上界，不主张已经得到猜测的双对数正常阶。

### 1. Result and outline

Write $q\prec p$ for primes with $q\mid p-1$. The height $H(p)$ counts vertices on a longest path $p=p_0\succ\cdots\succ p_h$. Write $\mathcal L(n)$ for the number of iterations of Carmichael's function $\lambda$ needed to reach $1$, starting at $n$. We use natural logarithms and set
$$
 L=\log X,\qquad T=\log L,\qquad B=T\log T.
$$
Throughout $X$ is sufficiently large.

**Theorem 1.** There are absolute constants $c,C>0$ such that for
$$
 C(L^2 T B)^{1/3}\le V\le L,\qquad \Omega=\frac{V^3}{L^2 B},
 \tag{1}
$$
one has
$$
 \begin{split}
 \#\{p\le X:H(p)>V\}&\ll (X/L)\exp(-c\Omega),\\
 \#\{n\le X:\mathcal L(n)>V\}&\ll X\exp(-c\Omega).
 \end{split}
 \tag{2}
$$
Here and throughout $p$ runs over primes and $n$ over positive integers. In particular, for every fixed $A>0$, the two heights are
$$
 O_A\left((\log X)^{2/3}(\log\log X)^{2/3}
                     (\log\log\log X)^{1/3}\right)
 \tag{3}
$$
outside sets of relative size $O_A((\log X)^{-A})$. There is also a simultaneous smoothness assertion for mixed words in $\varphi$ and $\lambda$ in §6.

The starting points are [Ford, Konyagin and Luca, Theorem 4 and §5](https://arxiv.org/pdf/0904.0473#page=5) and [Harland, Corollary 4](https://arxiv.org/pdf/1203.4791#page=3), with exponent $0.9503$. The single-chain argument in [Sieving the multipliers in a long prime chain](sieving-the-multipliers-in-a-long-prime-chain.md), hereafter [S], gives $0.8642$. We use **only** the elementary estimates of [S], §§2–3, and the integer transfer in §5. In particular there is no distributional hypothesis on primes in progressions.

Take the reciprocal measure $\mu(E)=\sum_{p\in E}1/p$. Suppose we want to transport a small exceptional set upwards across the band
$$
             \mathcal I(w,\delta)=\{p:e^w<p\le e^{(1+\delta)w}\}.
$$
For a large integer $s$ take $2s\delta$ slightly below one. We will pay a power $1-1/s$ on the small measure, by bounding an $s$-th moment over the bottom prime of paths in the band. For this moment the trivial union budget on the logarithms of the multipliers is $s\delta w$, not the length of a path times that quantity. We use the budget only once and apply one sieve to the tree of **different** edges. This gives an exponential factor $2s\delta$ per such edge. Across many bands the power retained is comparable to $(w/L)^2$; an exceptional cost at scale $w$ of order $w/B$ in the exponent therefore reaches the top at cost $w^3/(L^2B)$.

### 2. The local cost of sieving a tree

We give quantitative details because the moment order will vary. Keep $z=L^{10}$, $P=\prod_{p\le z}p$ and $W=\varphi(P)/P\asymp1/T$ as in [S]. Suppose $L^{1/2}\le w\le L$.

**One excluded class.** Uniformly for any one forbidden residue modulo each prime up to $z$ and $0<\rho\le1/T$,
$$
 \sum_{m\ge2}^{*}m^{-1-\rho}\le
       \frac{W}{\rho}\exp\big(O(\rho B+T^{-8})\big).
 \tag{4}
$$
Here the star excludes those residues. Take $H_1=\exp(10^4 T\log T)$. Above $H_1$, [S], proof of (5), bounds the sum by $(1+\rho)(W+O(T^{-10}))/\rho$ with this lowered cutoff: the Chinese remainder errors in its even truncation are $O(z^{2\lceil100\log T\rceil+1})=o(H_1T^{-10})$.

For $R\le H_1$ the number avoiding the classes is
$$
 \ll \frac{R}{1+\min(\log R,\log z)}.
$$
For large $R$ take $D_0=\min(z,R^{1/4})$ and use the elementary square of [S], §3, for one forbidden residue at each prime up to $D_0$. Its main term is
$R/\sum_{d\le D_0}^{\rm sf}1/\varphi(d)$, with error at most $D_0^2$. The denominator is at least $\sum_{d\le D_0}^{\rm sf}1/d\gg\log D_0$ (write each integer uniquely as a square times a squarefree integer). Partial summation up to $H_1$ gives $O(1+\log\log z+\log H_1/\log z)=O(\log T)$, uniformly in $\rho$. This proves (4).

**Tree convention.** Let a finite rooted tree have $k\ge1$ edges. For an integer $n$ at its root write the root form as $f_0(n)=n$ and the form of each new vertex as $m f(n)+1$ from its parent $f$, with a separate integer $m\ge2$ on each edge. Here the tree grows towards *larger* primes, the reverse of the usual Pratt orientation. Let $\xi(p)$ count the zeros modulo $p$ of the product of all forms, and put
$$
 S_z=\prod_{p\le z}(1-\xi(p)/p)(1-1/p)^{-k-1}.
$$
With all edge multipliers unrestricted, the same uniform auxiliary residue as in [S], (6), gives
$$
 \sum_{\boldsymbol m} S_z\prod_{e}m_e^{-1-\rho}
   \le \rho^{-k}\exp\big(O(k(\rho B+T^{-8}))\big).
 \tag{5}
$$
To see this take a uniform root modulo $P$ and the product over vertices of their unit indicators divided individually by $W$. Its expectation is $S_z$. Sum an edge to a leaf first. If the parent survives, exactly one class of that multiplier at each prime is excluded. Apply (4), remove the leaf and continue. The final normalized root indicator has mean one.

**Counting actual roots.** Put $N=k+1$. Suppose the sum of the logarithms of the distinct edge multipliers (one summand per edge, even for equal multiplier values) is at most $w$, and $N\le c_0 w/B$ for a small absolute $c_0$. Require all vertex values to be distinct primes greater than $e^w$. For fixed multipliers and $e^w\le Z\le X$, the number of possible integers $n\le Z$ is at most
$$
 Z\left\{
 S_z\left(\frac{2k}{ew}\right)^k
     \exp\big(O(T+\sqrt{k}+k^2 T/w)\big)
       +e^{-16kT}\right\}
 \tag{6}
$$
when $k$ exceeds an absolute constant. We detail the changes to [S], §3.

Every form $A n+B'$ has $0\le B'<A\le e^w$, by applying the single-path argument on the route to that vertex. Nonprimitive forms do not contribute. Proportional primitive forms are identical, which cannot contribute either by distinctness. The determinant product of slopes and pair determinants therefore has logarithm $O(N^2L)$. This is all that [S], (9), needs. The square there with $D=\exp(w/2-10NT)$ has error at most $Ze^{-16NT}$ and main term $Z/G$. With the notation of its Dirichlet series estimate, for $0<\sigma\le1/T$,
$$
 \log F(\sigma)=N\log(1/\sigma)-\log S+O(\sigma NT).
$$
Under the associated law the mean of $\log d$ is $N/\sigma+O(NT)$ and its variance is $O(N/\sigma^2)$, where $S$ is the full singular series (a zero local factor excludes all contributions). Take $\epsilon=C_0(N^{-1/2}+NT/w)$ and $\sigma=(1+\epsilon)N/\log D$ with $C_0$ a sufficiently large absolute constant. For $k$ above a large fixed constant and $X$ sufficiently large, $\epsilon<1/5$ and $\sigma\le1/T$. As before at least half the mass lies between $(1-3\epsilon)\log D$ and $\log D$ by Chebyshev. The cost in the exponent for $G^{-1}$ is $O(1+N\epsilon+N^2T/w)$, replacing $N$ by $k$ costs $O(T)$, and $S\le S_z\exp(O(L^{-6}))$. This proves (6). The root interval need not have multiplicative width comparable to the product of the multipliers: its only size input is $Z\ge e^w$.


### 3. The ancestor moment

Take
$$
  10\le s\le 100 T^2,\qquad
  \delta=\frac{1-1/s}{2s},\qquad
  1\le J\le c_1\frac{w}{s^2 B},
 \tag{7}
$$
with $s,J$ integers and $c_1>0$ sufficiently small. Assume $e^{(1+\delta)w}\le X$. For $q$ in $\mathcal I=\mathcal I(w,\delta)$ put
$$
 A_h(q)=\sum_{\substack{q=q_0\prec\cdots\prec q_h\\q_h\in\mathcal I}}
                   \frac{q}{q_h},\qquad A_0(q)=1.
$$
Then for absolute $c_2,C_2>0$,
$$
 \begin{split}
 \sum_{q\in\mathcal I}\frac{A_J(q)}q
       &\le \exp(C_2 T-c_2 J),\\
 \left(\sum_{q\in\mathcal I}
        \frac{(\sum_{0\le h\le J} A_h(q))^s}q\right)^{1/s}
       &\le \exp(C_2 T).
 \end{split}
 \tag{8}
$$

**Proof.** First take $1\le h\le J$ and expand the $t$-th moment of $A_h$, for $t=1$ or $s$. Inside the band a prime has at most one smaller neighbor under $\prec$ in the band: the product of two such primes would exceed $e^{2w}$. Thus two paths out of the same $q$ can share only an initial segment, possibly their whole length. The union of the $t$ ordered paths is a rooted tree with
$$
 h\le k\le th,\qquad
 \sum_{\text{edges }e}\log m_e\le t\delta w=:b .
$$
Indeed each individual path has multiplier product at most $e^{\delta w}$. The number of shapes, including which ordered paths use which branches, is at most $(2+t(h+1))^t$. To add a path, mark the last vertex it shares with the existing tree, then add a fresh chain to length $h$. In particular the number is $\exp(O(tT))$.

On one shape the product of the $t$ path weights is bounded by $\prod_e m_e^{-1}$: repeated edges only decrease it. Sum over $q$ on dyadic intervals up to $e^{(1+\delta)w}$, paying $O(1/Z)$ per prime on $(Z/2,Z]$, and over the multipliers. For bounded $k$ a trivial bound $(1+L)^{k+1}$ suffices. Otherwise use (6), applicable since $k\le tJ$ and $b\le w$. The additive error after summing over multipliers costs at most $e^{-16kT}(1+L)^k$ per interval. On the main term use
$$
 \rho=k/b,\qquad
 \prod_e m_e^{-1}\le e^k\prod_e m_e^{-1-\rho}.
$$
Here $\rho\le J/(\delta w)\ll c_1/(s B)\le1/T$. By (5), absorbing the number of intervals, the total main bound on this shape is
$$
 (2t\delta)^k
 \exp\big(O(T+\sqrt{k}+k^2T/w+k\rho B+kT^{-8})\big).
 \tag{9}
$$
In particular the cancellation of $k^k$ uses $b=t\delta w$ for the **whole tree**, not per edge. The last three losses are at most $k/(4s)$ in the exponent for $c_1$ small enough and $X$ large. When $t=s$, $2t\delta=1-1/s$, and an absolute constant times $\sqrt k$ is at most $k/(4s)+O(s)$. The bound per shape is then $\exp(O(T+s))$. When $t=1$, $2t\delta\le 1/10$, giving $\exp(O(T)-c_2 h)$. Including bounded $k$, errors and all shapes proves the first line of (8) and the second for each separate $h$. Minkowski and $J+1\le1+L$ give the stated second line, including $h=0$. $\square$

### 4. Transferring an exceptional set

For $E$ a set of primes at most $e^w$, let $E^+$ be its union with the primes in $\mathcal I$ from which a descending path, in at most $J$ internal edges of this band followed by **one** edge out, reaches $E$. Overshooting any number of intervening bands on that last edge is allowed. Put $\theta=1-1/s$. Then
$$
                    \mu(E^+)\le e^{C_3 T}\mu(E)^\theta .
 \tag{10}
$$
Indeed let $F$ be the primes in $\mathcal I$ with a smaller neighbor in $E$. Dropping primality in the upper variable gives $\mu(F)\le (1+L)\mu(E)$. The new mass is at most
$$
 \sum_{q\in F}\frac{\sum_{0\le h\le J}A_h(q)}q
       \le \mu(F)^\theta e^{C_2 T}
$$
by Hölder and (8). The old mass is absorbed using $\mu(E)\le1+L$.

Write $\mathcal B$ for the primes of the band starting a descending path with at least $J$ internal edges. Then
$$
                      \mu(\mathcal B)\le e^{C_2 T-c_2J}.
 \tag{11}
$$
To see this, count the first $J$ edges and use the first line of (8) in reverse. A single long internal segment is thus exponentially expensive; the exponent in (10) is needed only in the bands above it.

### 5. Choosing the bands at both ends

Set $U=V/10$, $D_*=\log(L/U)$, and $\omega=U^3/(L^2 B)=\Omega/1000$. By taking $C$ in (1) large we may assume $\omega\ge C_4 T$ with any required fixed $C_4$.

Start at $y_0=0$. While $y_i<D_*$ take
$$
 \begin{split}
 s_i&=\left\lceil(10+\min(y_i,D_*-y_i))^2\right\rceil,
       \quad \theta_i=1-1/s_i,\quad \delta_i=\theta_i/(2s_i),\\
 y_{i+1}&=y_i+\log(1+\delta_i),\qquad w_i=L e^{-y_{i+1}} .
 \end{split}
$$
Use $\mathcal I_i=\mathcal I(w_i,\delta_i)$, and stop after $m$ bands, so $y_m\ge D_*$. They cover the primes from $X$ down to $e^{L e^{-y_m}}$, excluding that lower endpoint. All have $w_i\ge U/2\ge L^{1/2}$, and $10\le s_i\le 100 T^2$.

Here are the elementary estimates behind this schedule:
$$
 P_i:=\prod_{r<i}\theta_r\asymp e^{-2 y_i},\qquad
 \sum_{i<m}P_i\ll1,\qquad
 \sum_{i<m}e^{2y_i}\ll e^{2D_*},\qquad m\ll T^3 .
 \tag{12}
$$
In either the $y_i$ or the $D_*-y_i$ coordinate, every interval $[n,n+1)$ for a nonnegative integer $n$ contains $O((10+n)^2)$ starting points, by their spacing. This gives the sums of exponentials and the bound on $m$. Also $\sum_{i<m}s_i^{-2}\ll1$ by using the nearer endpoint, and
$\log\theta_i+2(y_{i+1}-y_i)=O(s_i^{-2})$. This proves the product estimate. In particular, the moment order may be small near **both** endpoints without a loss in the power.

Use the integer budgets
$$
                   J_i=\left\lceil c_5\omega\, e^{2y_i}\right\rceil.
$$
They satisfy (7) for suitably small absolute $c_5>0$. In fact
$$
 \frac{s_i^2 B J_i}{w_i}
 \ll c_5(11+D_*-y_i)^4 e^{-3(D_*-y_i)}+o(1)
$$
uniformly, the rounding error being negligible. By (12) we have
$$
           J_i P_i\gg \omega,\qquad
           K:=\sum_{i<m} J_i\ll U/B .
 \tag{13}
$$

Mark the set (11) in band $i$ and extend it upwards by (10) in order $i-1,\ldots,0$. Its final log measure is at most
$$
    P_i(C_2T-c_2J_i)+C_3T\sum_{r<i}P_r
            \le O(T)-c_6\omega .
$$
An empty set requires no estimate. Taking $C_4$ large and uniting over $i$ gives a set of primes $\mathcal E$ with
$$
                         \mu(\mathcal E)\ll e^{-c_7\Omega}.
 \tag{14}
$$
If a descending path uses at least $J_i$ internal edges in any band, take the first such band met along it. The root lies in the corresponding extended set: the path visits earlier bands in order, possibly skipping some, with fewer than their budgets of internal edges. Consequently for $p\notin\mathcal E$, **every** descending path from $p$ has at most $K$ vertices above $e^U$. In each visited band before going below that floor it has at most $J_i$ vertices. Continuing from at most $e^U$ adds at most $2+U/\log 2$ vertices. Thus $H(p)\le V$. By (14) the exceptional count is at most $X\mu(\mathcal E)$, giving the first assertion of (2) after absorbing $L$ into the exponential.

### 6. Integer roots and smoothness

Outside the second exceptional bound of (2), for every word in $\varphi,\lambda$ of length at least $K$ the value at $n$ has no prime factor greater than $e^U$. Here $K\ll V/(T\log T)$ as in (13).

Indeed discard $n$ divisible by a member of $\mathcal E$ at proportional cost (14). In the forest starting at prime factors of $n$, it remains to exclude:

* a prime power $q^b>e^U$, $b\ge2$, dividing $n$ or a predecessor $p-1$ within the first $K$ levels;
* two occurrences of the same prime $q>e^U$ among the first $K+1$ levels, starting with distinct prime factors at level zero and using distinct children at each vertex.

As in [S], (12), $\sum_{q^b>e^U,\ b\ge2,\ q^b\le X} q^{-b}\ll L e^{-U/2}$, and a step up from modulus $d$ by a predecessor costs at most $(1+L)/d$ in reciprocal mass. For a repeated prime, go up separately from $q$ on both arms to the different children $a,b$ of the fork, then use modulus $ab$ at that fork (direct divisibility if the fork is the integer). This counts even reconverging arms by dropping any restrictions other than the distinctness of $a,b$ needed at the fork. The total extra proportion is
$$
              \ll \exp(O(KT)-U/2)\ll e^{-U/3},
$$
by (13), since $T/B=o(1)$. This is negligible in (2).

As long as the large primes are present, they are squarefree in each iterate and are exactly the successive generations above $e^U$, for either map: the two exclusions prevent repeated factors from a single parent or two parents. Hence by time $K$ none remain. For the pure $\lambda$ iterates each prime-power component at that time is also at most $e^U$, since different components contribute by least common multiple, not product. Now $\lambda$ preserves least common multiples and takes a number at most $e^U$ to $1$ in at most $2+U/\log 2$ steps. Thus $\mathcal L(n)\le K+2+U/\log 2\le V$. This proves Theorem 1. $\square$

The argument explains two separate limitations. The loss of a factor two in the logarithmic band width comes from the single root sieve, **not** from counting forks. The power loss in (10) is a different issue: only a moment of the number of ancestors is available, and the exceptional set need not be typical for that count. Nothing in (2) asserts that the exponent $2/3$ is optimal.
