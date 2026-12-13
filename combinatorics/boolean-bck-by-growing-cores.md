# Boolean BCK by growing cores

*Research manuscript, 13 December 2026. Proposed proof, not externally refereed. No priority claim.*

> **导读**　九个布尔变量排成三阶方阵，要求每行、每列恰一个 1，却不允许单位阵。本文把它的不可删数上界降到 $`O(n^{4/3})`$，而且对依次加入、每步都能排除一个旧解的约束链也成立。与三色 BCK 不同，这里不能把一行当成一个已有变量。主要观察是方阵的行列平衡会把任一大值送到一整圈；一旦固定圈中的一个变量，另外所有位置都能用圈上的变量线性读出。为处理链，我们按时间放大一个高最小度的核，给新方向付费，不要求真解能沿时间一直延拓。

## 1. The bound

The Boolean predicate **BoolBCK** accepts the $`3\times3`$ permutation matrices other than the identity. A clause specifies the nine variables in order. On n variables let L be the maximum length of a list such that at each step some Boolean assignment satisfies all earlier clauses but falsifies the new one. The non-redundancy number NRD requires the stronger condition that each clause have a witness satisfying *all* the other clauses. If measuring chains by number of sets rather than strict inclusions, the maximum chain of solution sets has length $`L+1`$: starting from any chain, at each strict decrease one may choose a lost assignment and one of the new defining clauses that it violates. The converse uses the prefixes of the list.

**Theorem 1.** For BoolBCK,

```math
           \operatorname{NRD}(n)\le L(n)=O(n^{4/3}).
           \tag{1}
```

The same upper bound holds if any subset of the six permutation matrices is taken as the accepting set.

[Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, Theorem 1.2](https://arxiv.org/pdf/2610.38664v1#page=3) prove $`O(n^{3/2}\log^{5/2}n)`$ for non-redundancy. We use their permutation encoding and quadratic detection, but a different dimension argument. We do not claim that $`4/3`$ is sharp. This is also **not** the three-variable predicate over three colors; see [the separate ordered area bound](the-exponent-of-bck-nonredundancy.md) for that problem. The present proof is independent of it.

For example, given arbitrary nonnegative weights one can keep a reweighted subset of

```math
      O\big(\epsilon^{-2} n^{4/3}\log^6(2n)\big)
```

clauses preserving the total weight of violations to relative error $`\epsilon\in(0,1)`$ simultaneously for all assignments. Merge duplicates and apply [Brakensiek and Guruswami, Theorem 1.3](https://arxiv.org/pdf/2411.03451#page=7) to the binary code of violation patterns on the list. There are at most $`n^9`$ coordinates and a triangular witness matrix with diagonal ones has order at most L. This is an existence assertion.

## 2. Fixing one entry

Choose witnesses for an ordered list. There are at most $`n+1`$ steps at which the witness produces a non-permutation on its own clause. Indeed for each such step the witness gives a wrong sum on some row or column. Use on that step the affine polynomial summing the entries on that line minus one. The evaluation matrix using those polynomials and those witnesses is triangular with nonzero diagonal, of rank at most $`n+1`$.

For each remaining step its own witness gives a forbidden permutation. Pass to a sublist with the same forbidden permutation $`\pi`$. We need at most six such lists. Each witness in the sublist gives a permutation on its own and all earlier clauses, and gives $`\pi`$ only on its own among this prefix. Give a different copy of a variable to each of the nine positions where it is used, always using the same copy for a given position. This makes the nine labels in any clause distinct, including when the original clause had repeated variables. Set $`m\le9n`$ for the number of labels, t for the length of this sublist. The witnesses still work.

Regard the positions as the edges of $`K_{3,3}`$, joining row vertices to column vertices. Call a real matrix a flow if all its row and column sums are zero. Each permutation matrix minus the constant matrix with entries $`1/3`$ is a flow.

We use three elementary facts.

1. For every simple cycle C its entries determine a flow linearly. Its complement is a forest: two edge-disjoint cycles would have to be two rectangles, but any two rectangles in this graph share an edge. In a forest one can also solve for the missing entries successively at leaves.
2. A nonzero entry of absolute value b of a flow is on a simple cycle with all absolute values at least $`b/9`$. Direct the edges according to the sign, using row to column for positive entries. The resulting nonnegative circulation is a sum of at most nine positive simple cycles, by repeatedly subtracting the minimum on a directed cycle. At least one of the cycles through the given edge contributes at least $`b/9`$.
3. On the six permutation matrices, for any two positions x and y in different rows and different columns the indicator of $`\pi`$ equals

```math
                     \pm X_x X_y+\text{an affine function of the entries}.
                     \tag{2}
```

Indeed $`X_x X_y`$ indicates one permutation. The span of the entries as functions on the permutations has codimension one: an annihilating vector on the six permutations has opposite values at the two permutations using any one position. These pairs join the three even to the three odd permutations in a complete bipartite graph. Hence the annihilator is the sign character. Taking the sign in (2) to cancel that character proves the assertion.

For any cycle C containing x we can take y on C as well, since C has at least four edges. By the first fact all the affine terms in (2) can be taken on C, by centering first.

**Lemma 2 (one fixed label).** Fix a set U of labels and $`x\in U`$. The number of clauses in the sublist having a cycle through x using only labels of U is at most $`2\#U+1`$.

**Proof.** Choose such a cycle in each indicated clause. By (2) the forbidden permutation is detected there, on permutation inputs, by a polynomial in the span

```math
                 1,\quad X_z,\quad X_x X_z\qquad(z\in U).
```

We may choose a different polynomial in that span for every clause. The submatrix on the chosen clauses and their witnesses is triangular with ones on the diagonal: the polynomial used at an earlier clause is correct at every later witness. This proves the dimension bound. $`\square`$

A cycle need not be prescribed in the lemma, and multiplicities of cycles and repeated labels across different clauses do not enter it.

## 3. A bound on new dimensions

Consider any sublist induced on a set V of labels, at any prefix or on the full list. Suppose every label in V occurs at least D times in that sublist. Write $`d_x`$ for its actual degree there. Let E be the vector space of real functions on V that give a flow on each of those clauses and use the norm

```math
                       \|h\|^2=\sum_{x\in V}d_x h_x^2.
```

For $`h\in E`$ and $`h_x\ne0`$ set $`U=\{y:|h_y|\ge|h_x|/9\}`$. Every clause at x has a cycle as in Lemma 2. Thus

```math
   d_x\le 3\#U,\qquad
   \|h\|^2\ge D(\#U)h_x^2/81,\qquad
   |h_x|^2\le 243\|h\|^2/D^2 .
   \tag{3}
```

The last inequality also holds when $`h_x=0`$.

For $`W\subseteq V`$, put $`E(W)=\{h\in E:h|_{V\setminus W}=0\}`$. Then

```math
                \dim E(W)\le {243\over D^2}\sum_{x\in W}d_x.
                \tag{4}
```

Indeed take an orthonormal basis of $`E(W)`$. At each coordinate x the sum of squares of its values is the squared norm of evaluation at x on this space, bounded by (3). Multiply by degrees and sum. The restriction to W on the right of (4) is essential for the ordered bound.

In the non-redundant case one could now take a high minimum degree subsystem, use (4) on the whole of it, and count quadratics in the dimension of the flow space. For ordered witnesses this is not enough, since witnesses to early clauses need not give flows on later ones.

## 4. Paying for the core as it grows

Assume $`t\ge 8m`$, and put $`D=\lfloor t/(4m)\rfloor`$. At time j take the first j clauses and let $`V_j`$ be their D-core, the maximal label set whose induced list has minimum degree at least D. This set exists by unions, may be empty, and is obtained by peeling labels of degree below D and discarding their incident clauses. We have

```math
                    \varnothing=V_0\subseteq V_1\subseteq\cdots\subseteq V_t.
```

Call a step j **tested** if its entire clause is already in $`V_{j-1}`$.

**Lemma 3.** At most $`Dm`$ steps are not tested.

**Proof.** For each clause not tested charge it when it first lies wholly inside the core, or at the end if this never happens. Put $`W_j=V_j\setminus V_{j-1}`$. In the list at time $`j-1`$ induced on $`V_j`$, peel $`W_j`$ down to the old core. This is possible since the old core survives, and nothing larger could survive even in the entire old list. Every previously untested clause first entering now and present before j is charged on one of the peelings, at cost at most $`D-1`$ per peeled label. The new clause adds at most one to this count, and only if $`W_j\ne\varnothing`$. Thus the total charged at j is at most $`D\#W_j`$. The final outside labels are charged at most $`D-1`$ each by peeling the final list. Sum these disjoint payments. $`\square`$

Let $`E_j`$ be the space of real flows on the induced core list at time j, regarded as a space of functions on $`V_j`$, with $`E_0=0`$. Restricting $`E_j`$ to $`V_{j-1}`$ gives a subspace of $`E_{j-1}`$, not necessarily the whole space. By (4), writing $`d_{j,x}`$ for current core degrees, the kernel dimension satisfies

```math
         h_j=\dim\ker(E_j\longrightarrow E_{j-1})
                   \le {243\over D^2}\sum_{x\in W_j}d_{j,x}.
```

In particular, since the $`W_j`$ are disjoint and the degrees are no larger than the final degrees in the whole list,

```math
                        h:=\sum_j h_j\le 2187 t/D^2 .               \tag{5}
```

Enlarge these spaces to $`P_j\supseteq E_j`$ on $`V_j`$ such that the restriction $`P_j\to P_{j-1}`$ is onto and its kernel has dimension $`h_j`$. Start with zero. At step j take $`E_j`$ together with arbitrary extensions of a basis of a complement of its restriction inside $`P_{j-1}`$. This has exactly the asserted property. Thus $`\dim P_t=h`$, and any element of any $`E_j`$ is the restriction of an element of $`P_t`$. Elements of $`P_t`$ need not solve the final system.

At a tested step j, the centered witness restricted to $`V_{j-1}`$ belongs to $`E_{j-1}`$. Take such an extension to $`P_t`$. On the j-th and all earlier tested clauses the values are unchanged. On this space use for each tested clause a polynomial of degree at most two detecting $`\pi`$, after undoing the centering. Their evaluations at the extensions give the triangular matrix again. By (5),

```math
       3t/4\le t-Dm\le {h+2\choose 2}
                \ll (1+t/D^2)^2.
```

Here $`t\le {m+2\choose 2}`$ already by the elementary quadratic bound, so $`t/D^2\gg1`$, and $`D\ge t/(8m)`$. It follows that $`t^3\ll m^4`$, proving Theorem 1. $`\square`$

## 5. What the proof requires

The following formulation separates the dimension improvement from the special graph. Take finitely many real local coordinates, a finite set of patterns lying in a translate of a linear space F, and one distinguished forbidden pattern. Suppose that for each coordinate x and each inclusion-minimal nonempty support C of a vector of F with $`x\in C`$, the indicator on the patterns is representable on C by a linear combination of

```math
                  1,\quad X_z,\quad X_x X_z\qquad(z\in C).
                  \tag{6}
```

Assume also that the indicator is quadratic on all the patterns. Then an ordered list with witnesses in the patterns on their prefixes, and with this forbidden pattern only at their own step on the prefix, has length $`O(n^{4/3})`$.

Indeed for $`h\in F`$ with $`h_x\ne0`$ there is some such C with $`\min_{z\in C}|h_z|\gg |h_x|`$, with a constant depending only on F. To see this, put $`A=\{z:|h_z|\ge c|h_x|\}`$. If no vector of F supported on A is nonzero at x, evaluation at x on F is a linear combination of evaluations outside A. The sum of absolute coefficients can be bounded uniformly by taking one choice for each of finitely many A, impossible for c small enough. Otherwise take a minimal support in A with x nonzero. It is inclusion-minimal among all nonempty supports, since one could subtract a multiple of a vector on a proper nonempty sub-support to cancel one of the other entries. This proves the claim. Now (6) gives Lemma 2, and the proof of §§3–4 is unchanged apart from constants and the use of the fixed translation on each coordinate. Copies by position allow translation depending on position. This formulation does not cover an arbitrary quadratic condition without the local requirement (6).
