# Reciprocal labels for the full Catalan five
## Five disjoint variable classes with almost logarithmic reuse

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　把一条约束看成两个不交集合和一个剩余元素。要单独挑出它，左右各有一组必须一起改色的约束。如何让两组恰好只碰一次？给集合贴上一个有理函数，它的极点就是集合里的元素。从同一个集合删去任意一点，所得标签全在一条直线上。由此，两组各自走一圈产生的高度变化只占很小的空间，而且没有共同的非零方向。再用一个线性压缩同时保住所有约束，就能让每个变量平均复用接近对数次。

### 1. Result

Let
$$
 C=\mathrm{Cat}_5=\{01012,11111,12201,22222,20120\},\qquad
 C^+=C\cup\{00000\}.
$$
A list of ordered five-tuples of variables is non-redundant for $C$ relative to $C^+$ if each tuple has a private assignment of the variables in $\{0,1,2\}$ giving it $00000$ and giving every other tuple a word of $C$. Let $\operatorname{NRD}(C\mid C^+,n)$ denote its maximum length on n variables. Ordinary non-redundancy only requires the private tuple to receive some word outside $C$.

**Theorem.** With natural logarithms, for all large n,
$$
 \operatorname{NRD}(C,n)\ \ge\ \operatorname{NRD}(C\mid C^+,n)
  \ \ge\ \left(\frac12-o(1)\right)n\frac{\log n}{\log\log n}.       \tag{1}
$$
The five positions can use disjoint sets of variables.

[Brakensiek, Guruswami, Jansen, Lagerkvist and Wahlström, Appendix C, Theorem 28](https://arxiv.org/pdf/2605.19055#page=23) give a polynomial separation for the projection onto the first **four** positions. The separate note [Superlinear non-redundancy for the full five-term Catalan predicate](the-full-catalan-five-predicate.md) retains all five, obtaining $\Omega(n(\log n)^{1/3})$ by recording cubic moments. We use its two-component witness principle, with a different graph and a different separation argument. We do not get a polynomial separation for the full predicate.

The six states are as follows, with $U\ne V$:
$$
\begin{array}{c|cccccc}
 (U,V)&(0,1)&(0,2)&(1,2)&(1,0)&(2,0)&(2,1)\\ \hline
 \text{word}&00000&01012&11111&12201&22222&20120 .
\end{array}                                                        \tag{2}
$$
The first two entries report $U,V$ up to relabelling. The remaining three report, in order, the locations of colors $0,2,1$: at U, at V, or absent. Each report has its own fixed coding, as seen in (2).

### 2. Two families of complete bipartite graphs

Fix integers $a\ge k\ge2$ and a ground set E of size $N=2a+k$. The base graph has left vertices $(A,j)$ and right vertices $(B,i)$, with $|A|=|B|=a$ and tags $j,i\in[a]$. Join them when $A\cap B=\varnothing$, with no condition on the tags. Each edge has k slots indexed by $r\in E\setminus(A\cup B)$.

We will use a cover: vertices have a height in a vector space G, and a left-to-right step adds a prescribed vector depending only on the base edge. A right-to-left step subtracts it. In particular each incident base edge lifts uniquely at any given lifted vertex.

For a base edge $(A_0,j_0),(B_0,i_0)$ and slot t put
$$
              X=A_0\cup\{t\},\qquad Y=B_0\cup\{t\}.
$$
Thus $X\cap Y=\{t\}$. Use the following two induced subgraphs; an unspecified tag is arbitrary:
$$
\begin{array}{c|c|c}
 &\text{left vertices}&\text{right vertices}\\ \hline
 P&(X\setminus\{r\},j_0),\quad r\in X &(B,i),\quad B\cap X=\varnothing\\
 Q&(A,j),\quad A\cap Y=\varnothing &(Y\setminus\{s\},i_0),\quad s\in Y.
\end{array}                                                        \tag{3}
$$
Both are complete bipartite. They meet just at the two ends of the base edge. For any **lift** of this edge, take the connected components $\mathcal P,\mathcal Q$ containing it in the respective inverse images. Both components are induced.

**Separation lemma.** We can take one cover working simultaneously for every lifted edge and choice of slot, with the following properties:
1. The only common vertices of $\mathcal P,\mathcal Q$ are the two ends of the chosen lifted edge.
2. Every edge between the two components belongs to at least one of them.

For the least power of two $q\ge N$, we may take
$$
                     |G|=q^{2k+\lceil100a/\log q\rceil}.            \tag{4}
$$

### 3. Loop spaces

Choose distinct $\alpha_e\in\mathbb F_q$ for $e\in E$, and take a separate injective label map $j\mapsto\gamma_j$ from $[a]$ to the same field. Set
$$
 F_A(z)=\prod_{e\in A}(z-\alpha_e),\qquad
                 L(A,j)=(1/F_A(z),\gamma_j,1).
$$
The first component belongs to the vector space over $\mathbb F_q$ spanned by the N simple fractions $1/(z-\alpha_e)$, by partial fractions. Define $R(B,i)$ in the same way with variable w. In the tensor product of these two augmented spaces put
$$
                    H((A,j),(B,i))=L(A,j)\otimes R(B,i).           \tag{5}
$$
Use signed sums of H along walks, with the orientation of §2. These are the uncompressed height changes.

In a complete bipartite graph, every closed-walk sum as in (5) lies in the tensor product of the spans of left and right **differences** of labels: subtract a fixed label on each side, since terms involving just one endpoint cancel around the walk. On the left side of P,
$$
      \frac1{F_{X\setminus\{r\}}(z)}
              =\frac{z-\alpha_r}{F_X(z)}.
$$
Consequently the left differences lie on the line generated by $u_X=(1/F_X,0,0)$. On its right the sets B all lie in $E\setminus X$ of size $a+k-1$. With denominator $F_{E\setminus X}$ the numerators are monic of degree $k-1$, so differences have degree at most $k-2$. Tag differences add at most one dimension; the constant coordinate cancels. Write $D_X$ for the space spanned by these right differences, and $D_Y$ for the corresponding left difference space for Q. Each has dimension at most k. Thus the P and Q loop sums lie, respectively, in
$$
                W_P=u_X\otimes D_X,\qquad W_Q=D_Y\otimes u_Y,         \tag{6}
$$
where $u_Y=(1/F_Y(w),0,0)$. Looking at the residue at $z=\alpha_t$ in the first factor kills $W_Q$ and is injective on $W_P$. Hence $W=W_P\oplus W_Q$ has dimension at most $2k$.

### 4. Separating the extra edges and compressing

First consider any base edge from a P-left vertex to a Q-right vertex. Its sets are $X\setminus\{r\}$ and $Y\setminus\{s\}$. Disjointness forces $r=t$ or $s=t$, so the edge belongs to Q or P, respectively. Whenever the lifted endpoints are in $\mathcal P,\mathcal Q$ in this order, it belongs to the corresponding lifted component, since one endpoint is already there.

Now take a base edge from a Q-left vertex $(A,j)$ to a P-right vertex $(B,i)$. If the left vertex is the chosen base left endpoint the edge belongs to P, and similarly at right it belongs to Q. Again this suffices in the lift, using the other endpoint. Otherwise call it an extra edge. There is a linear functional $\phi$ on the left augmented space vanishing on every P-left label but not on $L(A,j)$:
* If $A\ne A_0$, then $A\cap Y=\varnothing$ forces some $e\in A\setminus X$ by cardinality. Take the residue at $\alpha_e$.
* If $A=A_0$, use the tag coordinate minus $\gamma_{j_0}$ times the constant coordinate.

The reflected functional $\psi$ vanishes on all Q-right labels and not on $R(B,i)$. Thus $\phi\otimes\psi$ kills every P and Q edge value, and detects the extra edge. It kills W as well: $\phi$ kills $u_X$ and $\psi$ kills $u_Y$.

Start at the chosen base left endpoint, walk in Q to the left end of the extra edge, traverse it, and return via P to the starting point. Its uncompressed sum h is nonzero modulo W by this test. All choices of the two paths give sums in the same affine space $h+W$, by (6).

Choose a linear map $\pi$ from the tensor product to G of (4) over $\mathbb F_q$, such that
* it is injective on W for every chosen edge and slot;
* no corresponding affine space $h+W$ of an extra edge maps through zero.

Indeed the base has $M\le 2^{2N}a^2$ edges. There are at most $kM(1+M)$ spaces to check, each of size at most $q^{2k}$. For a uniform random linear map each prescribed nonzero vector is killed with probability $1/|G|$. The failure probability is at most $kM(1+M)e^{-100a}<1$. This argument needs no independence between spaces. It also permits finite deterministic search.

Use height increments $\pi H$. A common lifted vertex projects to one of the two base endpoints by (3). From the chosen lift of that endpoint it can be reached by a path in each component, projecting to two closed walks. Their projected height changes agree. By directness and injectivity on W they both vanish, proving property 1. A lifted extra edge between the components would give a closed lifted walk as above, hence some element of $h+W$ mapped to zero. This proves property 2 and the lemma. $\square$

### 5. Clauses and private assignments

Use a clause for each slot r on each lifted edge from a vertex l over $(A,j)$ to a vertex b over $(B,i)$. Keys of equal value within each row of the following table represent the same variable; different rows use separate variables. The vertices l and b include their heights.
$$
\begin{array}{c|c|c|c}
 \text{position}&\text{report}&\text{key}&\text{multiplicity}\\ \hline
 1&U&(l,B,r)&a\\
 2&V&(b,A,r)&a\\
 3&\text{location of }0&(b,j,A\cup\{r\})&a+1\\
 4&\text{location of }2&(l,b)&k\\
 5&\text{location of }1&(l,i,B\cup\{r\})&a+1
\end{array}                                                        \tag{7}
$$
The first two multiplicities come from the free tag. In the third position any element of the union may be removed to become r, and the base edge lifts uniquely at b; likewise at l for the fifth position.

Fix a desired exceptional slot t and use the components from §2. At any left vertex of $\mathcal P$, let $r_P$ be the missing element of X. At any right vertex of $\mathcal Q$ let $r_Q$ be the missing element of Y. For every clause set
$$
\begin{array}{c|l}
 \text{left endpoint}& U\\ \hline
 \mathcal P &0\text{ if }r=r_P;\quad
             2\text{ if }r_P\in B;\quad 1\text{ otherwise}\\
 \mathcal Q\setminus\mathcal P&2\\
 \text{neither}&1
\end{array}
\qquad
\begin{array}{c|l}
 \text{right endpoint}& V\\ \hline
 \mathcal Q &1\text{ if }r=r_Q;\quad
             2\text{ if }r_Q\in A;\quad 0\text{ otherwise}\\
 \mathcal P\setminus\mathcal Q&2\\
 \text{neither}&0 .
\end{array}                                                        \tag{8}
$$
The two tests in each first row are disjoint since r avoids A and B.

On the chosen lifted edge the exceptional slot gives $(0,1)$ and its other slots give $(1,0)$. On any other edge of $\mathcal P$ one has $U\ne2$, since B avoids X. Also $V=2$: this is automatic unless its right endpoint is the common right endpoint. In that case its left set must be $X\setminus\{r_P\}$ with $r_P\ne t$ by uniqueness of the lift at the common right vertex, so $t\in A$. On any other edge of $\mathcal Q$ one similarly has $U=2,V\ne2$.

On an edge in neither component, at most one endpoint belongs to their union, by inducedness and the separation lemma. A left endpoint in the union gives $U=2$: indeed, if in $\mathcal P$, this edge's B must contain $r_P$, else the edge is in $\mathcal P$. The reflected assertion holds at right. The values at endpoints outside the union are 1 on the left and 0 on the right. Thus U and V are distinct everywhere and only the desired slot has $(0,1)$.

To see that (2) specifies an actual variable assignment, U and V clearly respect their keys and the location of 2 is independent of the slot. At a fixed right vertex, $U=0$ selects no slots if it lies outside $\mathcal P$, and otherwise exactly the whole group with $j=j_0$ and $A\cup\{r\}=X$. Indeed all the edges in that group are in $\mathcal P$ by (3) and lifting at that vertex. Moreover $V=0$ is constant there outside $\mathcal Q$, and in $\mathcal Q$ it says $r_Q\notin A\cup\{r\}$. Hence the location of 0 respects position three. At a left vertex the slots giving $V=1$ are absent or the whole group with $i=i_0$ and $B\cup\{r\}=Y$; in $\mathcal P$ we have $U=1$ exactly when $r_P\notin B\cup\{r\}$, and outside it this test is constant at the vertex. This verifies position five, completing the witness construction.

### 6. The leading constant

Take $a=\lceil k\log\log(k+10)\rceil$. With
$$
        M=\binom{2a+k}a\binom{a+k}a a^2
$$
base edges, the clause count and variable count are
$$
     m_k=kM|G|,\qquad
     n_k=m_k\left(\frac1k+\frac2a+\frac2{a+1}\right).
$$
Since $k=o(a)$, $a=o(k\log k)$ and $\log q\sim\log k$, (4) yields
$$
              \log n_k=(2+o(1))k\log k,\qquad m_k/n_k\sim k .
$$
For any large n take the largest k with $n_k\le n/\log n$. The preceding asymptotic at k and $k+1$ gives $k\sim\log n/(2\log\log n)$. Use $\lfloor n/n_k\rfloor$ disjoint copies and pad with unused variables. The used fraction tends to one. While witnessing one copy, all other copies can use the constant assignment 1. This proves (1). $\square$
