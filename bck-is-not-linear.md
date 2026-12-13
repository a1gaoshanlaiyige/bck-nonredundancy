# BCK non-redundancy is not linear

*Research manuscript, 13 December 2026. Proposed proof; not externally refereed. No priority claim.*

> **导读**　每条约束要求三个变量的颜色恰好是 $`0,1,2`$ 的一个排列，唯独不许按这个顺序排列。若每条约束都不可删，约束数能否由变量数的常数倍控制？下面给出否定答案。每个坐标方向加一整层约束，不同方向共用同一批格点变量；要让某一条恰好犯规，把其余方向的位置压成三个比特，按位取“或”。两个六边形的涂色表保证所有方向同时相容。

## 1. Statement

A list of clauses is **non-redundant** if, for every clause, some assignment falsifies exactly that clause. Write $`\operatorname{NRD}(R,n)`$ for the largest possible size with predicate $`R`$ on $`n`$ variables. Use ordered arguments and

```math
 \mathrm{BCK}=\{021,102,120,201,210\}\subseteq\{0,1,2\}^3 .
```

In particular $`012`$ is the one *forbidden permutation*. The nine-bit predicate BoolBCK accepts the three-by-three permutation matrices other than the identity.

**Theorem 1.** For all sufficiently large $`n`$, with natural logarithms,

```math
 \begin{aligned}
 \operatorname{NRD}(\mathrm{BCK},n)&\ge
    (1/3-o(1))\,\frac{n\log n}{\log\log n},\\
 \operatorname{NRD}(\mathrm{BoolBCK},n)&\ge
    (1/9-o(1))\,\frac{n\log n}{\log\log n}.
 \end{aligned}
 \tag{1}
```

For BCK the variables can be given three disjoint types, one per argument, and each falsifying witness uses only permutations on the whole list. In both cases the list itself has a satisfying assignment.

[Brakensiek, Conlon, Guruswami, He, Nie, Sankar and Yu, Theorems 1.1–1.2 and the following paragraph](https://arxiv.org/pdf/2610.38664v1#page=3) give upper bounds $`O(n^{4/3})`$ and $`O(n^{3/2}\log^{5/2}n)`$ respectively and discuss the linear lower bounds. They ask in [§6, PDF p. 22](https://arxiv.org/pdf/2610.38664v1#page=22) whether a linear upper bound for BCK is possible. Equation (1) rules it out. It does not determine the sharp order. The proof is independent of any upper bound; compare the separate manuscript [An ordered area bound and the exponent of BCK non-redundancy](the-exponent-of-bck-nonredundancy.md).

The same lower bounds hold for the number of successive strict decreases of solution sets: use the clauses in any order. For the **complements** of these predicates even an unweighted instance can require retaining every clause to preserve its value on all assignments up to any multiplicative error smaller than one, even with arbitrary reweighting. Indeed, each witness satisfies just its own complemented clause.

## 2. Variables and clauses

Let $`G`$ be a simple bipartite graph of girth at least six, with vertex classes $`A,B`$ and edge set $`E`$. Put $`m=|E|`$ and take an integer $`k\ge1`$. Use a variable $`C_{\mathbf e}`$ for each $`\mathbf e\in E^k`$. For every coordinate $`j`$ and every fixed tuple $`\mathbf f`$ of the other $`k-1`$ edges, use a private copy of the vertices of $`G`$ as variables
$`A_{j,\mathbf f,a}`$ for $`a\in A`$ and $`B_{j,\mathbf f,b}`$ for $`b\in B`$. Call this copy a **slice**. Write $`\mathbf e_{-j}`$ for the tuple with coordinate $`j`$ deleted.

For each $`j,\mathbf e`$, writing $`e_j=ab`$ with $`a\in A`$ and $`b\in B`$, take

```math
 \mathrm{BCK}\bigl(A_{j,\mathbf e_{-j},a},
                   B_{j,\mathbf e_{-j},b}, C_{\mathbf e}\bigr).
 \tag{2}
```

The counts are

```math
      N=m^k+k m^{k-1}|V(G)|,\qquad T=k m^k .
 \tag{3}
```

A constant per type, for example $`0,2,1`$ respectively, satisfies all the clauses. To prove non-redundancy we will first assign the shared variables $`C_{\mathbf e}`$. It will then suffice to solve an independent edge-color completion problem on each slice: an edge carries its assigned third color, and the two endpoint colors must complete the ordered triple, with precisely one prescribed exception in the entire instance.

## 3. Two small cycles

Use two copies of $`C_6`$ with vertices numbered from zero in cyclic order. Their even vertices are of type $`A`$ and odd vertices of type $`B`$. Edge $`t`$ joins vertex $`t`$ to vertex $`t+1`$, with indices modulo the cycle length. In every test, the even endpoint supplies the **first** argument regardless of traversal direction.

**Folding.** Given any specified edge of $`G`$, there is a bipartition-preserving graph map to $`C_6`$ (not requiring surjectivity) taking that edge to edge 5 (respectively 0) and taking no other edge there.

Indeed delete the specified edge in both graphs. The target is now a path of odd length $`L=5`$, measured from its endpoint 0 of type $`A`$. The path orders are 0–1–2–3–4–5 and 0–5–4–3–2–1 respectively. The specified endpoints in the source have distance at least five or are disconnected. Map a vertex in the component of the specified $`A`$-endpoint to the position given by its distance from that endpoint up to $`L`$, and for larger distances use $`L`$ or $`L-1`$ of the appropriate parity. Consecutive distances map to adjacent positions, and distances across an edge differ by exactly one. On other components send each edge to the last path edge respecting the bipartition. Thus the specified $`B`$-endpoint goes to the far endpoint, whether connected or not. Restoring the edges proves the claim.

**The tables.** States $`s`$ are the integers $`0,\ldots,7`$ viewed as three-bit masks. A string of eight colors is indexed from the left, starting at zero. The following table gives six vertex colors $`P_t(s)`$ and six edge colors $`Q_t(s)`$ on $`C_6`$, read down a single column of states.

```text
              vertex      edge
        t     P_t         Q_t
        0     00211222    11000000
        1     22122111    01010000
        2     10201222    21112111
        3     02020000    10101111
        4     21212222    00001111
        5     12120000    21002111
```

Every edge gives a permitted triple except edge 5 in state zero, which gives $`012`$. For example in state zero the vertex word is $`021021`$ and the edge word is $`102102`$. In general the endpoints are different and the edge supplies the remaining color.

For the second six-cycle give the six **edges**, in order, the masks

```math
             r=(0,1,3,2,6,4).
 \tag{4}
```

Write $`\vee`$ for bitwise OR. For any $`t\in\{0,\ldots,5\}`$ and any background mask $`b\in\{0,\ldots,7\}`$, prescribe the third colors on the second cycle by

```math
           \big(Q_t(b\vee r_u):0\le u<6\big).
 \tag{5}
```

These edge words always admit vertex colors giving **only permitted triples**. Here are all distinct words (5) and one choice of vertex word for each. The vertex word starts at vertex 0, the edge word at edge 0.

```text
         edge word     vertex word
          000000         121212
          000011         212120
          011000         120212
          100111         021202
          110000         202121
          110011         202120
          111100         202021
          111111         020202
          210012         102120
          211112         102020
```

The tables are finite certificates; for completeness §6 gives a direct checker. No search for a coloring at size $`N`$ is needed.

## 4. One exception in any dimension

Specify the desired exceptional clause $`(i,\mathbf e^*)`$. In coordinate $`i`$ fold $`G`$ to the first six-cycle as in §3 with $`e_i^*`$ distinguished. For $`j\ne i`$ use the second six-cycle with $`e_j^*`$ distinguished. Use the same map in all slices of a coordinate. Let $`u_j(e)`$ be the index of the image edge for an edge $`e`$ in coordinate $`j`$. Assign

```math
        C_{\mathbf e}
          = Q_{u_i(e_i)}
                \left(\bigvee_{j\ne i} r_{u_j(e_j)}\right),
 \tag{6}
```

with empty OR zero. Only the distinguished edge maps to mask zero in each of the other coordinates.

In an $`i`$-slice the state in (6) is constant on the slice. Pull back the six vertex colors in that state. The only possible exception occurs when the state is zero and $`u_i(e_i)=5`$. These two conditions together say exactly $`\mathbf e=\mathbf e^*`$ and the exceptional clause indeed receives $`012`$.

In a $`j`$-slice with $`j\ne i`$, both $`t=u_i(e_i)`$ and
$`b=\bigvee_{\ell\notin\{i,j\}} r_{u_\ell(e_\ell)}`$
are fixed. Therefore the edge colors are precisely the pullback of (5). Pull back the corresponding vertex word of the second table. This satisfies **every** clause in the slice, including the clause using $`C_{\mathbf e^*}`$ if present. These vertex choices are private to their slices, so they all work together.

This proves non-redundancy in (3).

## 5. Economical graphs

For a power $`q`$ of two use the points of $`\mathbb F_q^2`$ on one side and on the other all affine lines with direction one of

```math
                    (1,t),\qquad t\in\mathbb F_q .
```

Take incidence edges. There are $`q^2`$ points and $`q^2`$ lines ($`q`$ for each direction), with degree $`q`$ on each side, so $`m=q^3`$. No two points lie on two common lines. Hence the girth is at least six. Thus §2 applies and gives

```math
         N=q^{3k}(1+2k/q),\qquad T=kq^{3k}.
```

Take $`q`$ the smallest power of two at least $`k\log k`$ for $`k\ge3`$. Then $`\log N=(3+o(1))k\log k`$ and $`T/N=(1+o(1))k`$. To realize all large $`n`$, choose the largest $`k`$ with $`N\le n/\log n`$. Since $`\log N(k+1)/\log N(k)\to1`$, this gives
$`k=(1/3+o(1))\log n/\log\log n`$.
Take $`\lfloor n/N\rfloor`$ disjoint copies and pad by unused variables. In the other copies use the fixed satisfying assignment. This proves the first assertion of (1).

Finally replace each original variable by three Boolean variables indicating its three colors, using one row of a matrix for each argument of (2). The one-hot assignments from the witnesses give permutation matrices with the identity exactly at the target. No extra clauses enforcing one-hot assignments are needed for this lower bound. Apply the first assertion with $`\lfloor n/3\rfloor`$ original variables to finish the proof.

## 6. Table check

The same checker is available as [`verify_tables.py`](verify_tables.py).

The following Python code checks just the two constant-size tables, including the closing edge of each cycle.

```python
P = ["00211222", "22122111", "10201222", "02020000", "21212222", "12120000"]
Q = ["11000000", "01010000", "21112111", "10101111", "00001111", "21002111"]
r = [0, 1, 3, 2, 6, 4]
W = {
    "000000": "121212", "000011": "212120",
    "011000": "120212", "100111": "021202",
    "110000": "202121", "110011": "202120",
    "111100": "202021", "111111": "020202",
    "210012": "102120", "211112": "102020",
}
good = {"021", "102", "120", "201", "210"}

def check(p, q, exception=None):
    assert len(p) == len(q) and len(p) % 2 == 0
    for i, c in enumerate(q):
        a, b = p[i], p[(i + 1) % len(p)]
        w = (b + a if i % 2 else a + b) + c
        assert w in ({"012"} if i == exception else good)

for s in range(8):
    check("".join(x[s] for x in P), "".join(x[s] for x in Q),
          5 if s == 0 else None)
assert r[0] == 0 and all(r[1:])
assert {"".join(x[b | u] for u in r) for x in Q for b in range(8)} == set(W)
for q, p in W.items():
    check(p, q)
```
