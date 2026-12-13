# Tight links in Pratt trees
## A growing-generation path law, the height down to a moving floor and a subpower bound for the full height

*Research manuscript, 13 December 2026. Conditional on a progression estimate specified below. Not externally refereed. No priority claim.*

> **导读**　前驱树的一步是从素数 $p$ 走到 $p-1$ 的任一素因子。本文不限制相邻两点有多接近。只要考察到的最小素数还在 $\exp((\log X)^\alpha)$ 以上，就能数到增长代，保留末端的素数原值，并给出高度的正常阶和右偏差指数。关键是把过近的几步和随后一次较大的步长合起来筛，而不是逐步付费。全高度由此小于任意固定正次的 $\log p$，但尚未证得它的正常阶。结论以 Bansemer–Breyer 预印本的逐模估计为输入；该文自身带有双线性假设。

### 1. The statements and the input

A path has prime vertices $p_0,\ldots,p_h$ with $p_i\mid p_{i-1}-1$. Edges, not vertices, measure length. At a node we take the **distinct** prime factors of its predecessor, and retain different paths even if they subsequently meet. Write
$$
 N_h(p;Y)=\#\{\text{paths from }p\text{ of length }h\text{ ending at }p_h\ge Y\},
 \quad D_Y(p)=\max\{h:N_h(p;Y)>0\}.
$$
The empty maximum is $-1$. The ordinary height counted in vertices is $H(p)=1+D_2(p)$. Take $p$ uniformly prime in $(X,2X]$ and set
$$
 L=\log X,\qquad U=\log Y,\qquad R=\log(L/U).
$$
Throughout the moving-floor results $L^\alpha\le U\le L$ with any fixed $0<\alpha<1$. All logarithms are natural.

**Input (AP).** For each fixed $B>0$ suppose there is a set of exceptional moduli $\mathcal E$ satisfying
$$
 \#(\mathcal E\cap[1,Q])\ll_B Q(\log Q)^{-B}
$$
and, simultaneously for $q\notin\mathcal E$ sufficiently large and $x\ge q\exp(\sqrt{\log q})$,
$$
           \pi(x;q,1)=\frac{\operatorname{li}(x)}{\varphi(q)}
                           (1+O_B((\log q)^{-1/4})).              \tag{1}
$$
This is the case $h=1,\theta=1/2,\varepsilon=1/4$ of [Bansemer–Breyer, Theorem 4.1][BB] on their **hypothesis T1(1)**. We take (1) as a hypothesis in its own right. We are not verifying T1(1) or its derivation from other preprints. Only prime moduli are needed for the upper and first-moment results.

**Theorem 1 (a path measure).** Assume (AP). Let $R\to\infty$ and $h/R$ stay in a fixed compact subinterval of $(0,\infty)$. For some $\epsilon_0>0$ uniform in this range,
$$
           \mathbb E N_h(p;Y)=\frac{R^h}{h!}
                                    (1+O(U^{-\epsilon_0})).        \tag{2}
$$
More precisely, partition $[U,L)$ into $\lceil (L-U)U^{1/8}\rceil$ equal bins. Record the bins of $\log p_1,\ldots,\log p_{h-1}$ and the **exact prime** $p_h$. Give each path weight $1/(\pi(2X)-\pi(X))$ and normalize the resulting measure by its total mass. In total variation, up to $O(U^{-\epsilon_0})$, this is the same as drawing $h$ independent primes in $[Y,X)$ with probabilities proportional to $1/q$, sorting in decreasing order and recording the same data. Ties in this comparison need not be discarded. This is uniform sampling from **all paths**, not uniform choice of a path after drawing a root without bias.

**Theorem 2 (height).** Assume (AP). For any fixed $A>0$ and $s$ in a compact subinterval of $(1,\infty)$, uniformly for integers $h\ge0$,
$$
        \mathbb P(D_Y(p)\ge h)\ll_{\alpha,A,s}
                   (L/U)^s s^{-h}+L^{-A}.                         \tag{3}
$$
When $R\to\infty$, we have $D_Y(p)/R\to e$ in probability. For each fixed $c>e$,
$$
       \log\mathbb P(D_Y(p)\ge cR)
                         =-(c\log c-c+o(1))R.                      \tag{4}
$$
The same logarithmic estimate holds at $c=e$, with rate zero.

**Corollary 3.** Under (AP), for every $\epsilon,A>0$, apart from $O_{\epsilon,A}(\pi(X)L^{-A})$ primes up to $X$,
$$
                        H(p)\le(\log p)^\epsilon.                 \tag{5}
$$
The analogous assertion holds for the number of iterations of the Carmichael function to reach $1$, with $O_{\epsilon,A}(XL^{-A})$ exceptional integers up to $X$.

[Ford–Konyagin–Luca][FKL] proved the unconditional almost-everywhere bound $(\log p)^{0.9503}$ in Theorem 4. Their Conjecture 2 asks for normal order $e\log\log p$ for **the full height**. On the assumptions of [Bansemer–Breyer, §§8.1–8.12][BC], the lower half is already available and the height with every link restricted by $p_i\le p_{i-1}^\theta$ for fixed $\theta<1$ has a normal order and large-deviation estimates. Their [§8.12][OBS] points out two obstructions to the upper bound without that restriction: tight links and exceptional moduli near the bottom. We address tight links even when measuring thin path sets. We do **not** follow the exceptional moduli all the way down: the floor in (2)–(4) matters. The lower argument in §6 is the fixed-block argument of [FKL, §4][FKL] and [BC, §§8.7–8.8][MOM] with the base and density scaled to this floor. The new upper argument is in §§2–5.

### 2. A sieve bound and the two thresholds

We give the elementary fixed-dimensional bound used below. For $k$ integral linear forms of positive slope, pairwise non-proportional, let $\Delta$ be the absolute product of the slopes and the pairwise determinants. For $1\le n\le Z$, the number for which all values are primes $>Z^\xi$ is
$$
           \ll_{k,\xi}\frac{Z}{(\log Z)^k}
                                   \left(\frac{\Delta}{\varphi(\Delta)}\right)^k
                     \qquad(0<\xi<1).                              \tag{6}
$$
For completeness sieve by primes $2k<r\le Z^\eta$ not dividing $\Delta$, with $\eta<\xi$ small in terms of $k$. On their squarefree products put $g(d)=k^{\omega(d)}/d$, $b(d)=\prod_{r\mid d}g(r)/(1-g(r))$. Write $D=Z^{1/10}$ and $G=\sum_{d\le D} b(d)$ over this support. At least half the Euler product remains: the mean of $\log d$ under the full product weights is $\sum_r g(r)\log r\le k\eta\log Z+O_k(1)$, so apply Markov. Mertens gives $G\gg_{k,\xi}(\log Z)^k(\varphi(\Delta)/\Delta)^k$.

Take sieve coefficients supported there up to $D$ determined by
$\sum_{d:\,u\mid d}\lambda_d g(d)=\mu(u)b(u)/G$ for $u\le D$. Inversion gives $\lambda_1=1$ and $|\lambda_d|\le b(d)/g(d)\le d$. Majorize by the square of the sum of $\lambda_d$ over divisors of the product of the forms. The mean main term is
$$
      \sum_{d,e}\lambda_d\lambda_e g([d,e])
        =\sum_u b(u)^{-1}\left(\sum_{u\mid d}\lambda_d g(d)\right)^2=1/G
$$
by expanding $1/g((d,e))$. CRT rounding costs at most $O(D^6)$ in the count, since $k^{\omega([d,e])}\le de$. This proves (6). We shall also use
$\Delta/\varphi(\Delta)\ll_k\log(2\ell)$ when $\Delta\le\exp(O_k(\ell))$, directly by Mertens up to $\ell$ and bounding the number of larger prime factors.

For the upper proof work at any dyad $(x,2x]$, $\ell=\log x$, $U\le\ell\le L$. The floor $Y$ does not change during descent. A link from $p'$ to $q$ is **tight** if
$$
       m=(p'-1)/q<\exp(2\sqrt{\log p'}).
$$
Otherwise call it wide. The word *ordinary* means wide with $q\notin\mathcal E$. In a path of length $j$, all primes at generation $j$ counted along paths from a fixed root have product at most the root (induct on levels). In particular
$$
                      N_j(p';Y)\le(\ell+\log 2)/U.                  \tag{7}
$$

Fix any constant $C_0>0$ and cap the depth at $J=\lceil C_0\log L\rceil$. Let the weight per path be $s^j$ for $0\le j\le J$, with $s$ in a fixed compact subinterval of $(0,\infty)$. The total weight from any root is at most $L^{C_1}$, by (7), with $C_1$ fixed. Thus for any fixed $A_1$ we can ignore, at cost $O(\ell^{-A_1})$ in **mean total weight at this dyad**, roots with a first child $q\ge Y$ in $\mathcal E$. Indeed their proportion is
$$
             \ll \ell\sum_{q\ge Y,\ q\in\mathcal E}\frac1q
                         \ll_B \ell U^{1-B}
$$
by counting multiples, and $U\ge L^\alpha$. Choose $B$ sufficiently large once for the entire argument.

For a path starting with a tight link, put $V=\ell^{3/4}$. Continue down as long as the multipliers are $<\exp V$, **keeping this same threshold for the whole block**. Let $K$ be a sufficiently large fixed integer. The probability of seeing $K$ consecutive such links at the start is
$$
                          \ll_K(\log\ell)^{K+1}\ell^{-K/4}.
$$
Indeed fix the $K$ multipliers, of product $M$. The $K+1$ primes are linear forms in the bottom prime, all of size at least $x/(2M)$, and the bottom prime is at most $2x/M$. Two forms cannot be proportional: the higher is a positive multiple of the lower plus a strictly positive constant. The discriminant product in (6) is at most $\exp(O_K(\ell))$. Apply (6) and sum $1/M$ at cost $O_K(V^K)$, then divide by the number of primes at the root. Here and below we used that in a composition $u\mapsto m u+1$ with each $m\ge2$ the additive constant is smaller than the product of the multipliers. All links above our floor have $m\ge2$. Thus for $K$ sufficiently large even after the factor $L^{C_1}$ this case costs $O(\ell^{-A_1})$. If a path stops during this block, after $1\le k<K$ links, the same count bounds the **expected number** of these paths by $O_K((\log\ell)^{K+1}\ell^{-1/4})$ including their bounded weights.

### 3. An exit that pays for its prefix

The remaining tight case has $1\le k<K$ small multipliers, followed by the first $d\ge\exp V$, going to a child $r\ge Y$. The prefix product $M=m_1\cdots m_k$ satisfies
$$
 \sum_{\text{prefix}}\frac1M\ll_K
                   \sqrt\ell\, V^{k-1},                            \tag{8}
$$
because the first link is tight. Fix the prefix and $r$. Now **sieve in $d$**, not in the child $r$. There are $k+1$ required primes: $dr+1$ and its successive ancestors. Write $w=\log(x/(Mr))$. Necessarily $w\ge V-\log2$. The $k+1$ forms in $d$ satisfy the same determinant condition, and their values in the actual interval exceed $(2e^w)^{1/2}$ for large $x$ since $d\gg e^w$. Thus their count is
$$
                 \ll_K(\log\ell)^{k+1}\frac{x}{Mr\,w^{k+1}}.       \tag{9}
$$
In particular there is **no** need for $r$ to be outside $\mathcal E$ at this step.

Here is a precise form for passing any remaining weight through (9). Suppose $G(r)\ge0$ vanishes below $Y$, and on every lower dyad $(z,2z]$ in the partition below $x$, its mean over primes is bounded by $C(\log(2z)/U)^s$. Then
$$
           \ell\sum_{\substack{Y\le r\le 2x/(M\exp V)\\ r\ \rm prime}}
                    \frac{G(r)}{r\,w^{k+1}}
              \ll_{K,s} C(\ell/U)^s V^{-k}.                        \tag{10}
$$
For $r\ge x^{1/2}$, sum on dyads, each contributing at most a constant times $C(\ell/U)^s w^{-k-1}$ after multiplying by $\ell$. The values of $w$ increase by $\log 2$ per dyad and start at $V-O(1)$. For smaller $r$ one has $w\gg\ell$ since $\log M=O_K(V)$; summation of $u^{s-1}$ with $u=\log(2z)$ gives $O_s(\ell^s)$. These arguments include partial end dyads by positivity. Constants can be taken uniform on the specified compact $s$ interval.

Multiply (10) by (8) and the log losses in (9), including the bounded factors $s^{k+1}$. The resulting mean weight of all exiting paths is
$$
       \ll_{K,s} C(\ell/U)^s(\log\ell)^{K+1}\ell^{-1/4}.            \tag{11}
$$
The saving is $\sqrt\ell/V$, **not** a saving for every intervening link. This is the reason for the two different thresholds. Sieve estimates in individual short multipliers would miss the saving.

### 4. Closing the recursion without losing the exponent

For each root prime $r$ let
$$
         G(r)=\sum_{j\le J}s^j N_j(r;Y),
$$
and let $G_*(r)$ count with the same weights just paths containing a nonordinary link. They vanish below $Y$. We claim for $\ell\ge U$
$$
 \begin{split}
              \mathbb E_x G&\ll_s(\ell/U)^s,\\
              \mathbb E_x G_*&\ll_s U^{-\kappa}(\ell/U)^s,
 \end{split}                                                       \tag{12}
$$
where $\mathbb E_x$ averages over primes in $(x,2x]$, and $0<\kappa<\min(1/8,\min s/2)$. Dependence on the fixed $\alpha,C_0$ and compact interval is understood. We may take $A_1$ large, say $10$, in §2. All estimates are for sufficiently large $U$.

At any current dyad $(x,2x]$, the first child is $<x$. Partition the region below $x$ by repeated halving. There is at most one bottom dyad with $\ell<U\le\log(2x)$; there $G\le1$ and $G_*=0$. For nonnegative $g$, the ordinary first-link operation is bounded above by
$$
    s\sum_{Y\le q<x,\ q\ {\rm prime}}\frac{g(q)}q
                                    (1+O((\log q)^{-1/4})).         \tag{13}
$$
In fact a possible ordinary link implies $x\ge q\exp(\sqrt{\log q})$; apply (1) at both dyad endpoints and use the prime number theorem with logarithmic saving. The upper bound can include all primes, by positivity. For the recurrence one may use full $G$ or $G_*$ at the next step, since ignoring the decrease in the cap only enlarges the result.

We spell out the dyad approximation in (13), since a fixed factor at each step would change (2) and (4). For a sharper weight $1/q$ we need cumulative, not just dyadic, control. Prove (12) simultaneously on **all** dyads with lower endpoint at most $X$, by induction over successive bands $x_0<x\le2x_0$ starting from $x_0=Y/2$ (for $\ell<U$ the assertion just noted suffices). In (10) the original halving argument is unchanged. In (13) suppose the lower means obey
$$
   \mathbb E_z g\le (\log z/U)^s\{a-b(\log z)^{-\kappa}\}
                        \quad(\log z\ge U-\log 2)
$$
with $0\le b\le 1$ and $0\le a\le 2$, the bracket nonnegative on this interval. For $g=G$ a constant normalization will be made first. For $Y\le t\le x$ sum the upper bounds for $(t/2,t], (t/4,t/2],\ldots$ down to the floor. The increasing power expression at $u=\log t$ dominates all the earlier ones. Thus
$$
   \sum_{Y\le q\le t}g(q)\le\pi(t)(u/U)^s(a-bu^{-\kappa}),
          \qquad u=\log t .
$$
Every lower endpoint used is at most $x/2$. Partial summation, including the endpoint term and using $\pi(t)=t u^{-1}(1+O(1/u))$, bounds (13) by
$$
 \frac{s}{U^s}\int_U^\ell u^{s-1}(a-bu^{-\kappa})\,du
           +O_s\left((\ell/U)^s\ell^{-2\kappa}\right) .             \tag{14}
$$
The errors, including the derivative of the extra weight in (13) taken with a fixed positive constant, use $s>2\kappa$ and $2\kappa<1/4$.

First take $g=G/C$ for a large fixed $C$, $a=b=1$. The difference between the proposed bound and the integral main term is
$$
         1-\frac{s}{s-\kappa}U^{-\kappa}
             +\frac{\kappa}{s-\kappa}(\ell/U)^s\ell^{-\kappa}.
$$
This pays for the length-zero path, (14)'s error, §2's exceptions and (11) with the inductive bound. This proves the first estimate. Next take $g=G_*$, $a=2U^{-\kappa}, b=1$. The difference is now
$$
        \left(2-\frac{s}{s-\kappa}\right) U^{-\kappa}
             +\frac{\kappa}{s-\kappa}(\ell/U)^s\ell^{-\kappa}.
$$
There is no length-zero path. After an ordinary link one still needs a nonordinary link, so use (14) for $G_*$. For a tight first link use the **proved** bound for $G$ in (11); for exceptional moduli use §2. All errors fit the displayed difference, proving (12).

Markov's inequality at depth $h\le J$ now proves (3). For $h>J$ use monotonicity and take $C_0$ large enough in terms of $A$ and the compact range of $s>1$. This use of a cap avoids assigning a huge exponential weight to a rare path of unrestricted length.

### 5. The first moment with a literal last label

Assume now $R\to\infty$ and $s=h/R$ stays in a compact subinterval of $(0,\infty)$. Put $M_h=R^h/h!$. By Stirling,
$$
       s^{-h}(L/U)^s\ll\sqrt h\,M_h,\qquad
       L^{-C_2}\le M_h\le L^{C_2}                                  \tag{15}
$$
with $C_2$ fixed. Choose the cap to exceed $h$. By (12), paths with any nonordinary link contribute $O(\sqrt h\, U^{-\kappa}M_h)$ to the first moment. We compare the remainder in total variation **before** normalizing.

Write $\nu$ for reciprocal prime measure on $[Y,X)$, of mass $R+O(1/U)$ by Mertens. Give each strictly decreasing tuple of $h$ such primes mass $\prod_{i=1}^h 1/p_i$, recording it as in Theorem 1. Its total mass is $(1+O(h/U))M_h$, since in the independent experiment ties have probability $O(h^2/Y)$ for $R\ge1$. Call a record interior if the bins (including the bin of the last prime) are strictly decreasing, all choices of logarithms $u_i$ in them satisfy
$$
                 u_{i-1}-u_i>5\sqrt{u_{i-1}},\qquad u_0=L,
$$
and the exact last prime is not exceptional. Apart from the last restriction, the failures have model probability $O(h^2 U^{-1/2})$: for a specified larger logarithm $u$ the smaller must be within $6\sqrt u$, an interval of reciprocal mass $O(u^{-1/2})$, and likewise at the top. Exceptional labels in any position cost at most $O_B(h U^{1-B})$ in probability. Thus the model mass of the omitted records is power-small relative to $M_h$.

The log-bin width $b$ lies between $U^{-1/8}/2$ and $U^{-1/8}$. In any record admitting an ordinary path, the bins are strictly decreasing and every parent lower endpoint $z$ (including $X$) satisfies $z\ge q\exp(\sqrt{\log q})$ for **every** child $q$ in the next bin. This follows from the factor $2$ in the tight-link threshold. For nonexceptional $q$, subtract (1) at both endpoints, and compare $1/p'$ with $1/z$ on the parent bin $I$. We get
$$
  \sum_{\substack{\log p'\in I\\p'\equiv1\bmod q}}\frac1{p'}
       =\frac{\nu(\exp I)}{q}(1+O_B(U^{-1/8})).                    \tag{16}
$$
Here and below letters summed as vertices denote primes. The relative error uses $b+U^{-1/4}/b$, and the usual prime number theorem with log savings for the interval itself. Changing inclusion at a possible endpoint costs at most $1/z$, negligible since $z/q\ge\exp(\sqrt{\log q})$ and $L\le U^{1/\alpha}$. At the root the analogous **normalized count** is $(1+O_B(U^{-1/4}))/q$. These estimates hold also for every interior record; there the wide condition is automatic throughout.

Sum first at the root, then at $p_1$, and so on downwards, **never** averaging the last prime. For an upper bound drop the nonexceptional condition at a parent just when summing it, retaining it at the child. Formula (16) bounds the ordinary-path mass of every record by $(1+O_B(hU^{-1/8}))$ times its model mass (zero if no ordinary path is possible). For an interior record we can reverse the inequalities if at each stage we subtract the exceptional parents included in (16). Their **aggregate** cost at stage $i$ is at most
$$
       O\left(e^{2(R+1)}(2L/U)
                          \sum_{q\in\mathcal E,\ q\ge Y}\frac1q\right).
$$
Indeed the earlier bins carry product weights of total at most $\exp(2\nu([Y,X)))$ by distinctness and order; at the exceptional parent of weight $1/q$ we retain the actual suffix count, bounded by (7). This also follows by telescoping the successive replacements of the top prefix by (16), leaving the suffix unchanged. There is no factor for the number of bins. Taking $B$ sufficiently large, (15) shows that the total error summed over all stages is negligible. With (12) this proves (2) and the claimed normalized law for some $\epsilon_0>0$ (shrink it to absorb powers of $\log U$). In particular the upper bound in (4) follows by the first moment at $h=\lceil cR\rceil$.

### 6. Lower bounds to the same floor

We detail the adaptation of [BC, Propositions 8.14–8.15][MOM] so that only (AP), not a separate shifted-primes hypothesis, is required. Fix $k\ge2$ and $0<\beta<\gamma<\theta^k<1$. For $x<p_0\le2x$, count chains with $p_1\le x^\theta$, $p_{j+1}\le p_j^\theta$ for $1\le j<k$, ending in an arbitrary set $S$ of primes of $[x^\beta,x^\gamma]$. Set
$$
 G_j(v)=\frac{(\log(\theta^j/v))^{j-1}}{(j-1)!}\quad(0<v\le\theta^j),
 \qquad \sigma=\sum_{p\in S}\frac1p,\quad
 \Sigma=\sum_{p\in S}\frac{G_k(\log p/\ell)}p .
$$
Let $M_1$ be the number of chains, $M_2$ the number of ordered pairs of distinct chains with common root. For every fixed $B_0$ and $1/\ell\le\eta\le1/2$,
$$
 \begin{split}
 M_1&=\frac{x}{\ell}
           \left(\Sigma+O(\ell^{-1/4}\sigma+\ell^{-B_0})\right),\\
 M_2&\ll\frac{x}{\ell}
           \left((\eta+1/\ell)\sigma+\sigma^2/\eta\right).
 \end{split}                                                       \tag{17}
$$

Here are details of the estimates. Given a child $r\ge x^\beta$, the reciprocal sum of eligible parents at any step is $\ll1/r$: apply (6) to $mr+1$ on dyads above $r^{1/\theta}$, for which the available multiplier range has log length parameter $\log(p_{\rm parent}/r)\gg_{\beta,\theta}\ell$. At the top the count is $\ll x/(r\ell)$. Thus the number $w_j(p)$ of eligible suffixes from a vertex at level $j$ is $O_\beta(1)$ by the product bound and $\sum_p w_j(p)/p\ll\sigma$ for $j\ge1$. For nonexceptional $r\le x^{\theta^{j+1}}$, partial summation in (1) gives
$$
 \sum_{\substack{r^{1/\theta}\le p\le x^{\theta^j}\\p\equiv1\bmod r}}
              \frac{G_j(\log p/\ell)}p
     =\frac{G_{j+1}(\log r/\ell)+O(\ell^{-1/4})}{r}.
$$
Indeed the main integral in the log variable is $\int_{\log r/(\theta\ell)}^{\theta^j}G_j(v)\,dv/v$ and the weight has derivative $O(1/p^2)$ on the interval. Start with the normalized top count $1/r+O(\ell^{-1/4}/r)$ and iterate. At each stage (6) and bounded suffix multiplicity absorb exceptional vertices at cost $O_B(\ell^{1-B})$ in normalized units. This proves the first assertion of (17).

For the second split at the first fork, at a vertex $q$ of level $j$ with two different children $p,p'$. The number of prefixes arriving at $q$ is $\ll x/(q\ell)$ for $j>0$, by the same reciprocal estimates; for $j=0$ use the top interval. Write $q=mpp'+1$. For $m>x^\eta$, sieve this form for fixed $p,p'$ over dyads of $m$, costing $\ll1/(\eta pp')$ in reciprocal sum (or $\ll x/(\eta\ell pp')$ in top count). In fact the denominator on a dyad is $\gg\eta\ell$, and there are $O(\ell)$ dyads. With both suffix weights this gives the $\sigma^2/\eta$ term. For $m\le x^\eta$, drop just $w_{j+1}(p')\ll1$ and fix $p,m$. Sieve $p'$ and $mpp'+1$ by (6) on dyads with $p'\ge x^\beta$. The reciprocal sum of $1/p'$ is $\ll(m/\varphi(m))^2/\ell$ after all dyads; in the top case the count is $\ll(m/\varphi(m))^2 x/(mp\ell^2)$ when the interval is nonempty. Thus after summing with the other suffix weight we use
$$
                \sum_{m\le x^\eta}\frac1m
                          \left(\frac m{\varphi(m)}\right)^2
                             \ll 1+\eta\ell
$$
by expanding over squarefree divisors. This proves (17), with constants independent of $\eta$. No nonintersection condition below the fork was used.

Fix $c>0$ and $\lambda\ge0$ such that $\lambda>c\log c-c$. Choose $c'>c$ and then $\theta<1$ so close to $1$ that
$$
    v_0=1/c'+\log\theta>0,\qquad
          \lambda/c'+1+\log v_0>0 .
$$
Take $k$ sufficiently large, then fixed $\beta,\gamma$ with
$$
 e^{-k/c'}<\beta<\gamma<\theta^k,\qquad
       \int_\beta^\gamma G_k(v)v^{-1-\lambda}\,dv>8.              \tag{18}
$$
Indeed restrict to $k v_0-2\le\log(\theta^k/v)\le k v_0-1$ and use Stirling. Call $q\ge Y$ good if
$$
             D_Y(q)\ge c'\log((\log q)/U)-C_* .
$$
We claim for all $t\ge2Y$ at least
$$
              \delta\frac{t}{\log t}(U/\log t)^\lambda            \tag{19}
$$
primes in $(t/2,t]$ are good, with fixed $\delta>0$ small. Up to $t=2\exp(2U/\beta)$ choose $C_*$ large enough that goodness is automatic, and use the prime number theorem. Induct by doubling bands. At $t=2x$ above that range take the good primes of $[x^\beta,x^\gamma]$. Summing over contained dyads $(u/2,u]$ with endpoints $u=2^i x^\beta$ by the induction hypothesis gives
$$
        \Sigma\ge(1-o(1))\frac{\delta}{\log2}(U/\ell)^\lambda
                        \int_\beta^\gamma G_k(v)v^{-1-\lambda}\,dv.
$$
This is a lower Riemann sum since each prime contributes at least $G_k((\log u)/\ell)/u$ on its interval. Thin this set to $\Sigma=(4+o(1))\delta(U/\ell)^\lambda$, possible since each atom is $O(x^{-\beta})$. Now $\sigma\ll\delta(U/\ell)^\lambda$ as the kernel has positive minimum. Take $\eta$ a sufficiently small constant and then $\delta$ sufficiently small. With $B_0>\lambda+1$, (17) gives at least $M_1-M_2\ge3\delta(x/\ell)(U/\ell)^\lambda$ different roots. Each is good since $k+c'\log\beta>0$ absorbs the difference between $\log x$ and $\log(2x)$ in the height comparison. This proves (19).

As $R\to\infty$, good top primes have height at least $cR$. This proves the lower bound in (4) by taking $\lambda$ down to $c\log c-c$. For $0<c<e$ choose $\lambda=0$, $c<c'<e$ and fix $c/c'<\tau<1$. The reciprocal mass of good primes $q$ with $U\exp(\tau R)\le\log q\le L/4$ is $\gg R$ by (19). Count these divisors of $p-1$ at the top. By (1) for $q$ and products $qq'$ of distinct such primes, the mean is asymptotic to this mass and the second factorial moment is asymptotic to its square. Exceptional moduli cost $O_B(LU^{1-B})$ by counting multiples and unique factorization. Thus with probability tending to one at least one good divisor occurs; its height alone is at least $cR$ for large $R$. Together with (3) this proves the remaining assertion of Theorem 2.

### 7. Full height and prime powers

For (5) take $\alpha=\min(\epsilon/2,1/2)$, $U=L^\alpha$ and $J=\lceil C_0\log L\rceil$ with $C_0$ large. With arbitrarily large power saving in $L$, (3) at $s=2$ excludes paths of length $J$ above the floor. Below it the height is $\le U/\log2+2$, since every step except possibly the last reduces the prime by a factor of at least two. This proves the dyadic assertion.

For the Carmichael function one more observation is needed, since powers of a **small** prime may be large. Mark a prime $p'\ge Y$ when $p'-1$ has a divisor $q^a\ge Y$ with $q$ prime and $a\ge2$. The fraction of marked primes in any dyad here is $\ll L^2Y^{-1/2}$: for each $2\le a\ll L$ the reciprocal sum over integers $q\ge Y^{1/a}$ of $q^{-a}$ is $O(Y^{-1/2})$ by integral comparison, and we count multiples. For any fixed $B_1$ we claim that
$$
  F(p')=\sum_{j=0}^J\#\{\text{paths of length }j
                         \text{ from }p'\text{ ending at a mark}\}
   \quad\text{satisfies}\quad
             \mathbb E_x F\le U^{-B_1}(\ell/U)^2                 \tag{20}
$$
uniformly for $U-\log2\le\ell\le L$. Only the prime part of (AP) is used here.

To check (20), apply the same band induction as in §4, with path weight one. The bottom dyads have no further steps above the floor. An ordinary step costs at most
$$
      (1/2+o(1))U^{-B_1}(\ell/U)^2
$$
by (13) and partial summation with power $2$ in place of $s$ in the inductive majorant (the multiplier in (13) is now $1$). Exiting tight blocks cost $o(U^{-B_1}(\ell/U)^2)$ by (11) with the same majorant. For exceptional first children and $K$ consecutive short links choose $A_1>B_1+2$ and then $B,K$ large in §2. For a path **ending** during the initial block, fix all $k<K$ multipliers. Its possible marked endpoints lie in $[x/(2M),2x/M]$ and determine their root uniquely. The count of such endpoints is $\ll L^2Y^{-1/2}x/M$ by the multiples bound (also when the range straddles the floor). Summing over multipliers costs only $O_K((1+V)^K)$ in reciprocal weight. This includes $k=0$, so the remaining terms are negligible and (20) follows.

The Carmichael function respects least common multiples, by its prime-power formula and monotonicity on divisors. Its iteration count to $1$ is consequently the maximum of the counts for the prime powers exactly dividing the input. For an integer below $Y$ at most $U/\log2+2$ iterations are required: after the first step a value other than $1$ is even, and then $\lambda(m)\le\varphi(m)\le m/2$. Exclude initial integers with a prime power divisor $q^a\ge Y$, $a\ge2$, costing $O(XLY^{-1/2})$ up to $X$. For every remaining prime factor $p'\ge Y$ exclude also $N_J(p';Y)>0$ or $F(p')>0$. Their reciprocal prime mass is $O_A(L^{-A})$, by summing the dyadic estimates (12) at $s=2$ with Markov at $J$, and (20), over $O(L)$ dyads, with $C_0,B_1$ sufficiently large. Here $J$ is the **same** cap for all dyads. The total cost among integers is therefore $O_A(XL^{-A})$. For the retained prime factors every descent above the floor continues only through primes to exponent one, since a mark cannot have been met. The total iteration count is bounded by $J+1+U/\log2+2$. This gives the asserted bound on $(X/2,X]$ for integers; the prime argument applies there as well upon rescaling. Summing dyads down to $\sqrt X$ and discarding smaller inputs proves Corollary 3.

### Sources

- [Ford, Konyagin and Luca, *Prime chains and Pratt trees*][FKL], Theorem 4, Conjecture 2 and §4.
- [Bansemer and Breyer, *Multiplicative functions on shifted primes under a bilinear hypothesis*][BB], Theorem 4.1 and its status paragraph, p. 30. The constants in this input need not be effective.
- [Bansemer and Breyer, *Shifted primes: further consequences of a bilinear hypothesis*][BC], [fixed-block moments][MOM] and [the two obstacles][OBS].

[FKL]: https://arxiv.org/pdf/0904.0473#page=5
[BB]: https://zenodo.org/records/24986033/files/Bansemer-Breyer_Multiplicative-functions-on-shifted-primes.pdf?download=1#page=30
[BC]: https://zenodo.org/records/24986379/files/Bansemer-Breyer_Shifted-primes-further-consequences.pdf?download=1#page=70
[MOM]: https://zenodo.org/records/24986379/files/Bansemer-Breyer_Shifted-primes-further-consequences.pdf?download=1#page=78
[OBS]: https://zenodo.org/records/24986379/files/Bansemer-Breyer_Shifted-primes-further-consequences.pdf?download=1#page=91
