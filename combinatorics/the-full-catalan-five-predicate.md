# Superlinear non-redundancy for the full five-term Catalan predicate

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　五项消去问题有五种配对方式。已有超线性构造只须同时照顾其中四种。第五种也要保留时，可以把每条边换成一排格子，分别在左、右两端看它们。两端各自都有一张经过指定格子的子图；困难是它们可能在别处再次相遇。沿边记录三次以下的混合矩，恰好能排除第二次相遇和两图间不该有的连边。这样五类变量每个都能共用 $`k`$ 次，而总规模至多为 $`\exp(O(k^3))`$。

## 1. Result and a six-state description

Put

```math
       \mathrm{Cat}_5=\{01012,11111,12201,22222,20120\},\qquad
       \mathrm{Cat}_5^+=\mathrm{Cat}_5\cup\{00000\}.
```

Words are over $`\{0,1,2\}`$. A clause is an ordered five-tuple of variables. For the **relative** non-redundancy of $`\mathrm{Cat}_5`$ inside $`\mathrm{Cat}_5^+`$, require that each clause have a witness assigning it $`00000`$ and assigning all other clauses words of $`\mathrm{Cat}_5`$. Write NRD for the maximum list length on $`n`$ variables. The ordinary version allows any falsifying word.

**Theorem 1.** With natural logarithms,

```math
 \operatorname{NRD}(\mathrm{Cat}_5,n)
 \ \ge\ \operatorname{NRD}(\mathrm{Cat}_5\mid\mathrm{Cat}_5^+,n)
 \ \ge\ \left(\frac{1}{10\sqrt[3]{\log 3}}-o(1)\right)
                  n(\log n)^{1/3}.                                 \tag{1}
```

The lists can be taken with disjoint variable classes for the five positions.

[Brakensiek, Guruswami, Jansen, Lagerkvist and Wahlström, Appendix C, PDF pp. 23–24](https://arxiv.org/pdf/2605.19055#page=23) discuss this predicate and its relation to Mal'tsev embeddings. Their Theorem 28 gives a polynomial superlinear lower bound on the **projection onto the first four positions**. Here the fifth position is retained; (1) rules out a linear bound but is not a polynomial separation. Together with the separate manuscript [An ordered area bound and the exponent of BCK non-redundancy](the-exponent-of-bck-nonredundancy.md), it gives exponent one: after the renaming below, the last three entries alone give all six permutations.

Here is the precise encoding. Take two distinct colors $`U,V\in\{0,1,2\}`$. In the following order the pairs and the words are

```math
\begin{array}{c|cccccc}
 (U,V)&(0,1)&(0,2)&(1,2)&(1,0)&(2,0)&(2,1)\\ \hline
 &00000&01012&11111&12201&22222&20120 .
\end{array}                                                        \tag{2}
```

The first two positions record $`U,V`$ up to renaming (the second is $`V-1`$ modulo three). Positions three, four and five respectively report the location of colors **0, 2, 1**: at $`U`$, at $`V`$, or at neither. For each fixed color the three reports correspond bijectively to its three possible locations. Thus, after positionwise renaming, the last three entries jointly record a permutation. One may rename the three locations so that the missing word gives $`012`$. This proves the relative upper-bound reduction to BCK. For ordinary NRD, clauses witnessed outside the six words cost only $`O(n)`$: encode each variable by three indicators. The permutation equations on the three reports and consistency of the first two positions with those reports are affine equations in these indicators. A violation at a private witness provides an affine equation independent of the other private violations by evaluation. This also shows directly why keeping the two extra positions poses a lower-bound issue.

## 2. The base graph and its cover

Fix $`k\ge2`$. Use $`2k-1`$ ordinary coordinates and $`h=O(\log k)`$ tag coordinates, with $`h`$ even and $`\binom{h}{h/2}\ge k`$. Choose $`k`$ distinct tags, all of weight $`h/2`$. Let $`d=2k-1+h`$. Use $`\oplus`$ for bitwise exclusive OR, $`|w|`$ for Hamming weight, and $`e_r`$ for a singleton in an ordinary coordinate. A set of ordinary coordinates is also its incidence vector, extended by zero on the tags. Write

```math
               w=k-1+h/2 .
```

The two vertex classes of a bipartite graph are separate copies of $`\{0,1\}^d`$. Join $`x`$ on the left to $`y`$ on the right if

```math
          x\oplus y=X\oplus a,\qquad |X|=k-1,
                 \quad a\text{ one of the tags}.                     \tag{3}
```

Every edge has length $`w`$ in Hamming distance. An edge carries $`k`$ **slots**, indexed by $`r`$ outside $`X`$ among the ordinary coordinates.

Make a cover of this graph. In the rest of the proof, for moment calculations only, bits are regarded as elements of $`\mathbb F_3`$. Let $`\Phi(x,y)`$ be the vector of all squarefree mixed monomials of degrees two and three:

```math
             x_i y_j,\qquad x_i x_l y_j\ (i<l),\qquad
             x_i y_j y_l\ (j<l),
```

with all free indices ranging from 1 to $`d`$. There are $`d^2+2d\binom d2=d^3`$ entries. A vertex in the cover has one additional coordinate in $`\mathbb F_3^{d^3}`$, called its height. Every oriented step from $`x`$ to $`y`$ adds $`\Phi(x,y)`$ to the height; the reverse step subtracts it. In particular every base edge at a vertex has exactly one lift there. Connectedness of the cover is immaterial.

We use a simple observation repeatedly. On an oriented walk, sum edge values with sign $`+`$ on a left-to-right step and $`-`$ otherwise. A closed walk in the cover sums to zero on every polynomial of degree at most three in the bits $`x,y`$: pure terms telescope at the corresponding vertices, squares of bits can be removed, and mixed terms are included in the height. The same conclusion holds in coordinates

```math
                p=x\oplus u,\qquad q=y\oplus v
```

for any fixed $`u,v`$, since complementing a bit is affine. On closed walks in the **base** graph, pure terms still telescope, and the mixed moment sums in either choice of coordinates determine those in the other by this affine change.

## 3. Exactly one meeting

Fix any slot $`r_0`$ of any lifted edge with base endpoints $`x_0,y_0`$. Define

```math
 u=x_0\oplus e_{r_0},\qquad v=y_0\oplus e_{r_0},\qquad
 \omega=u\oplus v=x_0\oplus y_0.
```

A vector of **large type** means a set of $`k`$ ordinary coordinates together with one of the tags. Its weight is $`w+1`$.

In the base graph take the two induced subgraphs on the following vertex sets:

```math
\begin{array}{c|cc}
 & \text{left}&\text{right}\\ \hline
 P& x\oplus u=e_r & y\oplus u \text{ of large type}\\
 Q& x\oplus v\text{ of large type}& y\oplus v=e_s .
\end{array}                                                        \tag{4}
```

The subscripts $`r,s`$ may vary. In each inverse image take the connected component containing the chosen lifted edge. Call these components $`\mathcal P,\mathcal Q`$. Each is induced. In $`P`$, an edge at $`x=u\oplus e_r`$ is used exactly when $`r\notin X`$ in (3), and the corresponding slot is $`r`$. At a right vertex with $`y\oplus u=J\oplus a`$ of large type, its used edges are exactly those with tag $`a`$ and $`X=J\setminus\{r\}`$ for some $`r\in J`$. The reflected description holds for $`Q`$.

**Lemma 2.** The only common vertices of $`\mathcal P,\mathcal Q`$ are the two ends of the chosen lifted edge.

**Proof.** In the base the common left vertices have $`p=e_r`$ with $`\omega_r=0`$; the common right vertices have $`q=e_s`$ with $`\omega_s=0`$. These sets are joined by a matching: $`|e_r\oplus\omega\oplus e_s|=w`$ requires $`r=s`$.

First let a common lifted left vertex be reached by paths in the two components from the chosen left endpoint. For each ordinary $`i`$ with $`\omega_i=0`$, the test $`p_iq_i`$ equals $`p_i`$ on $`P`$ and $`q_i`$ on $`Q`$. Indeed on $`P`$, if $`p_i=1`$, then the edge has $`i\notin X`$ so that $`q_i=1`$, and likewise on $`Q`$. On the first path the signed sum is the difference of the two left endpoint bits, while on the second it is zero. The sums agree by the closed-walk observation in §2. Hence the putative common left vertex lies above $`x_0`$. The right assertion follows by symmetry starting on the right.

It remains essential to check the **height**. The two base paths are now closed. Their signed sums agree on every mixed monomial of degree at most three in $`p,q`$. All third moments with two distinct $`p`$ coordinates vanish along $`P`$ and those with two distinct $`q`$ coordinates vanish along $`Q`$. Thus all these common third moments vanish. Write $`M_{ij}`$ for the common sum of $`p_iq_j`$.

Put

```math
                   L(z)=\sum_l(1-2\omega_l) z_l .                    \tag{5}
```

On bits this represents $`|z\oplus\omega|-|\omega|`$ modulo three. On $`P`$, $`L(q)=1`$, while on $`Q`$ the vector $`q`$ is a singleton. Taking the two sums of $`p_iq_j L(q)`$ gives

```math
                         M_{ij}=(1-2\omega_j) M_{ij}.
```

This kills every column with $`\omega_j=1`$. For $`\omega_j=0`$, on $`Q`$ we have $`q_j=p_jq_j`$ (trivially also when $`j`$ is a tag coordinate). The sum of $`p_i p_j q_j`$ vanishes on $`P`$ for $`i\ne j`$, so $`M_{ij}=0`$ there as well. For the diagonal use the sum of $`q_j`$ on the closed $`Q`$ path. All common moments therefore vanish, so the height change on both paths is zero by §2. This proves the lemma. $`\square`$

**Lemma 3.** Every edge of the cover between a vertex of $`\mathcal P`$ and a vertex of $`\mathcal Q`$ belongs to at least one of these subgraphs.

**Proof.** For such an edge, any cubic test vanishing on both $`P`$ and $`Q`$ must vanish on the edge: join its endpoints back to a common vertex using paths in the corresponding components and apply §2. We allow tests of lower degree too.

Suppose first the left endpoint belongs to $`\mathcal P`$, the right to $`\mathcal Q`$. Then $`p=e_r,q=e_s`$. If either $`r`$ or $`s`$ lies outside $`X`$, the edge is in the corresponding component. If both are in $`X`$, then

```math
             \omega=X\oplus a\oplus e_r\oplus e_s
```

has weight $`w`$ only if $`r=s`$, with $`\omega_r=1`$. But in this case $`p_rq_r`$ vanishes along both components: a used slot $`r`$ requires $`r\notin X`$ on its edge and hence forces the opposite bit to be zero when $`\omega_r=1`$. The test is one on the proposed edge, a contradiction.

In the reverse case both $`p\oplus\omega=x\oplus v`$ and $`q\oplus\omega=y\oplus u`$ have large type. If $`p`$ is disjoint from the support of $`\omega`$, then it is a singleton, necessarily ordinary since the tag weight is unchanged. Thus the left endpoint also lies over $`P`$, and the edge from the right endpoint of $`\mathcal P`$ is an edge of $`\mathcal P`$. The same argument deals with $`q`$ disjoint from $`\omega`$.

Otherwise choose $`i,j`$ with $`p_i=\omega_i=q_j=\omega_j=1`$. Test with

```math
                    p_i q_j\,\big(L(p)+L(q)\big).
```

On $`P`$, if $`p_i=1`$, then $`p=e_i`$, so $`L(p)=-1`$ and $`L(q)=1`$. On $`Q`$ use the reversed argument. On the proposed edge, however, $`L(p)=L(q)=1`$, and $`2\ne0`$ in $`\mathbb F_3`$. This contradiction proves Lemma 3. $`\square`$

## 4. The five variable classes

Use one clause per slot per lifted edge. Locally at the left endpoint of that edge record

```math
             I=X\cup\{r\},\qquad (I,r,a),
```

and at the right endpoint record $`(J,r,a)`$ with $`J=X\cup\{r\}`$. Separate letters indicate that these records will be grouped at **different vertices**. The following table specifies all variables. Entries in different positions are never identified. A key includes the full indicated vertex, height included, or the full lifted edge.

```math
\begin{array}{c|c|c|c}
 \text{position}&\text{information in (2)}&\text{key}&
                     \text{index varying within the key}\\ \hline
 1& U &\text{left vertex},I,r&a\\
 2& V &\text{right vertex},J,r&a\\
 3& \text{location of 0}&\text{right vertex},J,a&r\in J\\
 4& \text{location of 2}&\text{lifted edge}& r\notin X\\
 5& \text{location of 1}&\text{left vertex},I,a&r\in I .
\end{array}                                                        \tag{6}
```

Each key thus occurs exactly $`k`$ times. In particular the last position does not get one new variable per clause.

## 5. Witnesses

Use the two components of §3 for the desired exceptional slot. At each lifted left vertex in $`\mathcal P`$ let $`r_P`$ be the ordinary coordinate with $`x=u\oplus e_{r_P}`$. Assign the following $`U`$ to each slot incident to that vertex:

```math
 \begin{array}{c|c}
 \text{left vertex}& U\\ \hline
 \text{in }\mathcal P
     &0\ \text{if }r=r_P;\quad
       2\ \text{if }r_P\in X;\quad 1\ \text{otherwise}\\
 \text{in }\mathcal Q\setminus\mathcal P&2\\
 \text{in neither}&1 .
 \end{array}                                                       \tag{7}
```

At each lifted right vertex in $`\mathcal Q`$ let $`r_Q`$ be specified by $`y=v\oplus e_{r_Q}`$. Use the reflected table for $`V`$, interchanging 0 and 1:

```math
 \begin{array}{c|c}
 \text{right vertex}& V\\ \hline
 \text{in }\mathcal Q
     &1\ \text{if }r=r_Q;\quad
       2\ \text{if }r_Q\in X;\quad 0\ \text{otherwise}\\
 \text{in }\mathcal P\setminus\mathcal Q&2\\
 \text{in neither}&0 .
 \end{array}                                                       \tag{8}
```

The first alternatives in each table cannot conflict since $`r\notin X`$.

On the target edge $`r_P=r_Q=r_0`$. Hence the chosen slot has $`(U,V)=(0,1)`$, and the other slots there have $`(1,0)`$. On any other edge of $`\mathcal P`$, the right endpoint is either in $`\mathcal P\setminus\mathcal Q`$, giving $`V=2`$, or is the common right vertex by Lemma 2. In that latter case use $`J=J_0`$, $`a=a_0`$ for the $`\mathcal P`$ slot at the common right vertex. Since this edge is not the chosen one its set $`X`$ contains $`r_0`$, so (8) again gives $`V=2`$. On all such $`\mathcal P`$ edges, $`U\ne2`$ because $`r_P\notin X`$. Likewise on every other edge of $`\mathcal Q`$ one has $`U=2,V\ne2`$. For an edge in neither component the left vertex is not in $`\mathcal Q`$ simultaneously with the right in $`\mathcal P`$, by Lemma 3. If its left vertex is in $`\mathcal P`$, then $`r_P\in X`$, hence $`U=2`$; similarly a right vertex in $`\mathcal Q`$ implies $`V=2`$. Lemma 3 again prohibits both $`U=2`$ and $`V=2`$ coming from opposite components. Also, both endpoints cannot belong to the same component since each is induced. Therefore $`U,V`$ are distinct everywhere and only the chosen slot gives $`(0,1)`$.

For clarity, on an edge in neither component, $`U=2`$ occurs exactly when the left endpoint belongs to at least one component, and $`V=2`$ exactly when the right endpoint belongs to at least one. At most one of these conditions holds. The remaining left value is 1 and the remaining right value 0.

Check that (2) now assigns a single value to each key in (6).

* $`U`$ is fixed by the left vertex and $`I,r`$; $`V`$ is fixed by the right vertex and $`J,r`$. Neither uses the tag separately.
* Whether $`U=2`$ or $`V=2`$ does not depend on the slot of the edge.
* $`U=0`$ holds precisely on the distinguished slot of every edge of $`\mathcal P`$, that is, the slot given by (4). At a fixed right vertex these are either absent or form the whole group with one fixed $`J,a`$, by §3. Meanwhile $`V=0`$ at a right vertex in $`\mathcal Q`$ says exactly $`r_Q\notin J`$, and outside $`\mathcal Q`$ it is constant at the vertex. This verifies position three.
* Interchange the two sides and colors 0 and 1 to verify position five. Explicitly, $`V=1`$ selects the distinguished slots of $`\mathcal Q`$, forming one group $`I,a`$ at each of its left vertices. At a left vertex in $`\mathcal P`$, $`U=1`$ says exactly $`r_P\notin I`$.

Thus the clause assignments come from an actual assignment of the variables. This proves the required private-witness property.

## 6. Size

The number of lifted edges is

```math
        M_k=2^d\,3^{d^3}\, k\binom{2k-1}{k-1}.
```

The number of clauses is $`kM_k`$ and the number of variables $`5M_k`$. Taking the least even admissible $`h`$ gives

```math
           \log(5M_k)=(8\log 3+o(1))k^3 .
```

For all large $`n`$ choose the largest $`k`$ with $`5M_k\le n/\log n`$, and take $`\lfloor n/(5M_k)\rfloor`$ disjoint copies, padding with unused variables. All copies not under test can be satisfied by any fixed permitted word, since the five positions have separate variables. Now $`k\sim(\log n/(8\log 3))^{1/3}`$ and the used fraction of the variable budget tends to one. This proves (1). $`\square`$
