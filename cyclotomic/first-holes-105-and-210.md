# First holes at orders 105 and 210, and along both prime families

*Research manuscript · 12 December 2026. Computer-assisted proof, not externally refereed. No priority claim.*

**中文导读。** 在 $105$ 次单位根凸包的前 $11$ 个整数倍中，每个整点都能用相应数目的单步（允许补零）拼出。到了第 $12$ 倍，第一次拼不出来。加上负号，也就是换成 $210$ 次单位根，答案仍然是 $12$。我们在固定的八维格上做有限计算，不用枚举原来的四十八维整点。这次计算同时给出两个无穷族的精确答案。

## 1. Statement

For $m>1$ let $L_m=\mathbb Z[\zeta_m]$ and let $C_m$ be the convex hull of the $m$th roots of unity in $L_m\otimes_{\mathbb Z}\mathbb R$. The first hole degree $\delta_m$ is the least positive integer $k$ such that some lattice point of $k C_m$ is not a sum of $k$ lattice points of $C_m$.

**Theorem.** For every prime $r\ge7$,

$$
     \boxed{\delta_{15r}=\lceil4r/3\rceil+2,\qquad
                      \delta_{30r}=r+5.}                         \tag{1}
$$

The answers are unchanged on raising any of the displayed prime factors to arbitrary positive powers, with no new primes. In particular $\delta_{105}=\delta_{210}=12$.

Call the first model positive and the second signed: a factor of two allows the negatives of all the steps without changing the lattice. We use the signed upper construction of [F, §4]. No lower bound with a separation hypothesis on the primes is applied here.

The determinant estimate in §2 is why a finite calculation suffices. In the positive model we use a one-dimensional family of trial dual certificates with two exceptional phases. In the signed model the certificate is a probability distribution on integer roundings of a common fractional center. No numerical optimization result is taken on trust.

## 2. Why denominators at most 28 suffice

The only lattice points in $C_m$ are zero and the steps. Indeed, use the Euclidean norm whose square is the average squared conjugate modulus. The steps have norm one, nonzero lattice points have norm at least one by the field norm, and the ball is strictly convex.

Index steps by the prime axes of sizes $3,5,r$, taking products of prime-order roots. For a table $T$ on the first two axes use the coordinates

$$
 V(T)_{ij}=T_{ij}-T_{i0}-T_{0j}+T_{00},
 \qquad 1\le i\le2,\quad 1\le j\le4 .
$$

These are the coordinates of its evaluation in the tensor basis dropping index zero on both axes, by the prime relations and the degree. The lattice is $\mathbb Z^8$. For the positive gauge $g$ minimize $\sum T_{ij}$ over nonnegative representatives, and for the signed one minimize $\sum|T_{ij}|$ over all representatives. Either gauge agrees with integer word cost on lattice inputs. Fixing an integral representative, all others differ by $u_i-v_j$. Round every $u_i,v_j$ down after adding the same uniform shift in $[0,1)$. This preserves allowed signs and expected cost because each entry goes to an adjacent integer with unchanged mean.

Write a three-axis lattice point using integral two-axis coefficients $X_z$, $0\le z<r$. Its real and integral word costs are respectively

$$
          s=\min_{b\in\mathbb R^8}\sum_z g(X_z-b),\qquad
          w=\min_{b\in\mathbb Z^8}\sum_z g(X_z-b).              \tag{2}
$$

Indeed the sole last-axis relation is the sum of all the last-axis roots, so changing a representative amounts to a common shift. At a first hole $w>\lceil s\rceil$. Choose $b$ at a vertex of the compact polytope of real minimizers. In every layer let $T_z$ be a minimizing table for $X_z-b$, itself a vertex among optimal representatives. Every entry has modulus strictly less than one, or we could subtract a step and get an earlier hole.

The polar consists of zero-row-sum, zero-column-sum matrices $P$ with $P_{ij}\le1$ in the positive case, or $|P_{ij}|\le1$ in the signed case. Use the inner $2\times4$ array as dual coordinates. Every edge is parallel to a simple alternating cycle of the bipartite graph of the axes: the unfixed entries at an interior edge point support a nonzero zero-line-sum direction, hence contain a cycle, and either small perturbation along it is allowed.

**Cycle test.** The alternating cycles $D$ with $D\cdot b\in\mathbb Z$ span the dual space. Otherwise move $b$ a little in both directions annihilating all these cycles. Each edge pairing with each $X_z-b$ retains its sign, including zero. A polar vertex maximizes precisely when it has no improving incident edge, so every gauge in (2) stays affine on this segment. Thus the whole segment minimizes, a contradiction.

The integer zero-line-sum lattice in the full table space has basis $(e_i-e_0)(e_j-e_0)^{\mathsf T}$, $i,j>0$. Its squared covolume is $3^4 5^2$ by the tensor Gram determinant. Each cycle has length at most six. Thus for any eight independent cycles their determinant in dual coordinates satisfies

$$
                      1\le|\det|\le6^4/45<29.                  \tag{3}
$$

Consequently the order $d$ of the phase $-b\bmod\mathbb Z^8$ is between 2 and 28 inclusive. Rank eight can be tested modulo 31. Also every layer costs at least one: otherwise every integral-pairing cycle, having both signs in the polar, pairs to zero with $X_z-b$, forcing an integral center.

### Generating the finite list

Multiply the phase by $d$ and record its two rows as five pairs $(a_i,b_i)$ modulo $d$, adjoining $(a_0,b_0)=(0,0)$. Set $c_i=a_i-b_i$. The cycle equations testing integrality have the form

$$
                         a_i-b_j-c_k=0\bmod d .                 \tag{4}
$$

Three different labels give a hexagon; two different labels a rectangle; three identical labels the zero condition. For the rank test identify the formal unknowns within each of the three sets of equal values separately. Impose every relation (4) that holds, now as a homogeneous equation on these unknowns over $\mathbb F_{31}$, fixing the first two anchor unknowns to zero. The labels with $i=j=k$ impose the definitions of the third group. The equalities used in the identifications are already forced by the rectangle equations. We want only the zero solution.

During generation we quotient by translations, permutations of rows and columns and multiplication by a common unit modulo $d$. This last operation preserves the rank condition but **is undone before testing costs**. Encode a pair as $ad+b$ with least nonnegative residues. For prime $d$ choose two columns realizing the smallest nonzero difference among all pairs and all its transforms by row permutations and units. Make these columns zero and that difference, respectively. Enumerate the other three in nondecreasing order, pruning any smaller transformed nonzero difference. For composite $d$ choose its least prime divisor $l$. Reduction modulo $h=d/l$ preserves all integral pairings, and the reduced tuple has exact order $h$ by primitivity. Lift all representatives at $h$ in all ways keeping the anchor zero. This is exhaustive because every unit modulo $h$ lifts to a unit modulo $d$. In either case retain primitive tuples of full rank and canonicalize them. Appendix A implements this test.

## 3. Positive upper witnesses

Mark $A=(0,0), B=(1,1)$ in each table. A pair $(i,J)$ prescribes a half-binary table: start with the indicator of the two marks, toggle row $i$ if $i\ge0$, then toggle all columns of $J$, and divide by two. Write $N=(-1,\varnothing)$ and $F_j=(-1,\{j\})$. Use the lists

- $r=7$: $(2,\{0,1,2\}),(1,\{0,2\}),(0,\{1\}),F_1,3N$;
- $r=11$: $(2,\{0,1,2\}),(1,\{0\}),(0,\{1\}),2F_0,2F_1,4N$.

Here prefixes denote repetitions. All layers agree modulo the lattice after evaluation, so define an integral point by using $X_z=V(T_z-T_0)$. Their total costs are 12 and 17. To exclude integral representations at these costs try centers $X_j-u$ where $u$ is zero or one of the fifteen steps. This suffices since the average budget is below two, so some layer would have integral cost at most one. The minima among the tested centers are 13 and 18 respectively; Appendix B includes this check.

To add three layers append $N,F_0,F_1$, keeping the reference $T_0$. Every center pays at least four on these extra layers. Form nonnegative matrices $U_z$ with row sums 5 and column sums 3. In each marked column put all three units at the mark on the layer flipping that column, and on each other layer split them equally between the other two entries. Fill the other three columns by dividing each residual row total equally between them. The residuals are nonnegative and each entry sums to three across the three layers. Now $1-U_z$ are polar matrices summing to zero and $U_z$ vanishes on the support of its layer. This gives the asserted lower bound by duality; the tables themselves cost four. Every prime in (1) is reached by one of the two starting lengths, using the lists purely as data in (2) even for intermediate composite lengths.

## 4. The positive lower bound

At the fractional optimum there are supporting matrices $P_z=1-U_z$ with $\sum_z P_z=0$ by linear programming duality. Each $U_z$ has the margins just used and vanishes on the support of $T_z$. The transportation polytope has exactly 360 vertices. All supports are connected by coprimality, vertex supports are trees by the cycle test for feasible perturbations, and leaf elimination gives integral values on trees. Thus we may list the nonnegative integral matrices of the required margins with seven positive entries. The program does so.

Decompose $U_z$ as a convex combination of vertices. Every vertex used still vanishes on the support of $T_z$. Given a vertex $U$ and a phase, the entire table $dT_z$ is determined: choose a representative of the scaled phase, add row and column constants making it zero on the tree, and reduce entries modulo $d$ into $[0,d)$. Denote the result by $R_U$, with cost $c_U=\sum R_U$ and evaluation $L_U=V(R_U)$. These scaled costs equal $g(L_U)$ by the polar $1-U$.

**Seven layers.** Put $g_0=\min_U c_U$. Keep the distinct $L_U$ with $c_U+6g_0\le11d$. Visit all multisets of seven of them with total scaled cost $s'\le11d$. Subtract one fixed retained vector from every retained vector and divide by $d$ to obtain integral coordinates $Y_i$. This common integral translation from the $X_i$ does not affect the costs in (2). Appendix B verifies in each case that some center $Y_j-u$ from the retained list, as in §3, gives integral cost $D$ with $dD<s'+d$, hence $D\le\lceil s'/d\rceil$. This excludes every earlier hole, not just holes in degree 11.

**At least eleven layers.** Apart from one phase, the following certificate holds for every tuple:

$$
                c_U+(1-U)\cdot y\ \ge\ 3d/2
                       \quad\text{for every vertex }U.          \tag{5}
$$

If $2g_0\ge 3d$ take zero. Otherwise try $y$ a real multiple of the sum of the distinct $L_U$ of minimum cost, intersecting the resulting rational intervals. For a single tuple at $d=3$ one instead takes $2/3$ times the sixth coordinate vector (row-major order, counting from one). The appendix checks the inequalities. Averaging over the decompositions and summing over layers gives $s\ge3r/2$, strictly larger than $\lceil4r/3\rceil+1$ for $r\ge11$.

**The exceptional phase.** It has order two and is the class of $(E_A+E_B)/2$, up to permutations. We give the short rounding argument to avoid relying on large-prime hypotheses. A connected zero tree forces

$$
             2T_z=\mathbf1_{\{A,B\}}\oplus P_x'\oplus Q_y',
$$

where $\oplus$ denotes addition modulo two and $P',Q'$ indicate row and column sets. Complement both if necessary so $h=\sum P_x'\le1$, and put $t=\sum Q_y'$. Call a layer special if $h=1$. At a mark $i$ put $\eta_i=P'_{x_i}-Q'_{y_i}$ and $u_i=U_z(i)$. A mismatch is $\eta_i\ne0$; let $a_0$ be the number of these. A matched mark has $u_i=0$. Off the marks $U_z$ is supported where $P'=Q'$, so

$$
                 5h-3t=\eta_A u_A+\eta_B u_B .
$$

The layer costs $1+(5h+(3-2h)t)/2-a_0$. In an ordinary layer every selected column must be marked and puts all three units at its mark. Using $\sum_z u_i=r$ on each mark yields

$$
       s=\frac{4r}{3}+\sum_{\rm special}
           \left(\frac{10}3-a_0-\frac13\sum_{\eta_i=+1}u_i\right).       \tag{6}
$$

There must be special double mismatches of both types (equal and opposite signs). In fact choose signs $\sigma_i=\pm1$ and add $\sum_i\sigma_i E_i/2$ to every layer, without changing the global point. The half-cut $\mathbf1_{P'\ne Q'}/2$ can be replaced by either full rectangle of the cut since their difference evaluates to zero. The remaining correction is $(1+\sigma_i)/2$ at a match and $(-1+\sigma_i)/2$ at a mismatch. A mismatch can have final coefficient zero by choosing the rectangle to include the mark just when $\sigma_i=-1$. If not, the cost against $U_z$ is $u_i$ for a positive sign and $3-u_i$ for a negative sign, repairing a negative coefficient by adding a full column. Matched marks and the rest of the cut cost zero against $U_z$. These costs are exactly the excess over $s$ since the $1-U_z$ sum to zero. In an ordinary layer choose independently by column. In a special layer only double mismatches can conflict: equal types need equal $\sigma_i$, opposite types need opposite $\sigma_i$. If a type were absent we could round with no excess.

If there were only two special layers, each of their four $u_i$ would lie in $[1,2]$: one can force a conflict on just that layer and violate the requirement at either mark, with either sign, so a cheaper repair would have integral cost below $s+1$. On the equal layer both discrepancies are negative and $-u_A-u_B\equiv5\bmod3$ forces both masses to be 2. On the opposite layer the positive mass minus the negative is $-1$, so they are 1 and 2. The two special totals are then 3 and 4, impossible since both must equal $r$ modulo three. Thus at least three special layers are needed. The equal double costs at least $4/3$ in (6) and every other special layer at least $1/3$, proving the required lower bound.

## 5. Signed rounding

The construction in [F, §4] at five columns gives a signed hole in degree $r+5$ for every $r\ge7$ in question. Suppose there is a first hole of degree at most $r+4$.

### An explicit two-axis norm

Write a vector as two rows $(a_j,b_j)$ with column zero adjoined. Form the three lists $a_j,-b_j,b_j-a_j$. Sort each list increasingly. Denote the sums over the lists of their respective first through fifth order statistics by $A,B,C,D,E$. Then

$$
  g=\frac{E+D-B-A+|C|}{2}+B_++A_++(-D)_++(-E)_+ .              \tag{7}
$$

Indeed, minimizing the absolute sum in a column over its additive constant gives its oscillation, half the sum of the absolute pairwise differences. It remains to subtract three real locations from the three lists, subject to their locations summing to zero. Without the constraint their medians attain the minimum $E+D-B-A$ before halving. If $C>0$, move the locations left by total $C$, first using intervals of slope one in the cost of moving, then three, then five. Their joint capacities at slopes one and three are $C-B$ and $B-A$. Moving in both directions is unnecessary by convexity. This gives (7), and $C<0$ is the reflected case. In particular the division by two is exact on integral inputs by §2.

### A finite list of possible layers

Every optimal $T_z$ has column medians zero. Its zero entries form a connected bipartite graph: otherwise assign different potentials to the graph components and take row potential minus column potential. This gives a nonzero perturbation vanishing at all zero entries. The absolute cost would be affine and hence constant on a short segment, contradicting the vertex choice.

In the following calculations quantities are scaled by $d$. In row order $(1,2,0)$ each column has phases

$$
                          (a_k-i,b_k-j,0)
$$

up to a column constant. The zero graph connects the three row labels. Thus at least two different pairs of rows are each zero together somewhere, so at least two of

$$
                 i\in\{a_k\},\quad j\in\{b_k\},\quad
                 i-j\in\{a_k-b_k\}                               \tag{8}
$$

hold modulo $d$. In particular the shifts are integral modulo $d$. Try all such pairs $(i,j)$. For each column, subtract any one phase so it becomes zero. Represent each resulting residue by every integer of modulus strictly below $d$, retaining column median zero. Their products over columns include all required tables, and a few harmless extra ones.

Let $g_0$ be the least sum of absolute entries on this list. The cycle test gives $g_0\ge d$ for **every** phase, since the integral-pairing cycles depend only on the phase. Each layer of a proposed hole costs at most

$$
       (r+4)d-(r-1)g_0\le 11d-6g_0
$$

in these units. Hence we discard phases with $7g_0>11d$ and tables exceeding the last bound. Evaluate the remaining tables, remove repeated vectors, and call the resulting set $\mathcal L$. For $L\in\mathcal L$ write $c_L=g(L)$ by (7). All the vectors agree modulo $d$.

### The rounding certificate

For each remaining phase Appendix B finds nonnegative rationals $\alpha,\beta$ and a probability vector $(\lambda_M)$ on $\mathcal L$ such that

$$
 \begin{aligned}
    &\sum_M\lambda_M\left(d\,g((L-M)/d)-c_L\right)
                 \le \alpha(c_L-d)-\beta
                       &&(L\in\mathcal L),\\
    &4d\alpha-7\beta<d. 
 \end{aligned}                                                    \tag{9}
$$

Indeed $L_z=d(X_z-b)$ is on the list. Choosing the same $M$ for all layers makes $b+M/d$ integral. The expected scaled excess of this rounded center over $ds$ is at most $\alpha(ds-rd)-r\beta\le4d\alpha-7\beta<d$. At least one integral cost is strictly below $s+1$, contradicting a hole. The single calculation at seven layers thus gives the lower bound for **every** $r\ge7$.

## 6. Powers and verification

Raising the prime exponents gives a direct sum of rotated copies of the original lattice, by grouping the powers according to their residues modulo $m/\operatorname{rad}(m)$ and using the degree formula. Each step lives in exactly one copy. Both real and integral costs add. A strict gap in any copy costs at least $r$ in real mass by the vertex argument of §2, which for this claim does not require minimality of the hole. The two targets in (1) are below $2r$. Thus below the target only one copy could have a strict gap, and all remaining costs are integers. Subtracting those costs would exhibit a hole in the single copy. The witnesses of course embed in one copy.

The complete finite verification is given below. Run Appendix A in Node.js, directing its standard output to the standard input of Appendix B in Python 3 with NumPy and SciPy. Keep assertions enabled. The linear programming routine proposes trial vectors for (9); only integer-verified vectors are accepted. The script uses progressively larger supports, rational reconstruction and a common denominator. Before the signed matrix product it bounds the sum of absolute terms in any row by $2^{62}$, so this check does not depend on machine overflow or LP tolerances. All other integer matrix calculations use small entries (the phase and its tree shifts involve only bounded sums of residues below 29), and the base-1000 keys in Appendix A have a leading zero and four more digits.

Output columns are $d$, number of classes before and after restoring units, positive phases and seven-layer multisets tested after the cost filter, signed phases and distinct layer vectors after the filter (summed over classes). For $16\le d\le28$ all counts are zero. In total the computation restores 7,016 classes, visits 8,454 positive multisets and verifies (9) on 3,728,041 signed rows.

```
2 3 3 3 1825 3 1308
3 12 17 3 1543 14 22827
4 36 61 15 516 57 51674
5 56 197 10 425 146 115997
6 258 496 40 564 448 280115
7 146 831 97 546 800 373720
8 328 1224 69 501 1055 558450
9 214 1260 119 551 1163 585440
10 315 1250 63 697 1061 623446
11 83 806 88 471 732 464207
12 146 574 44 395 470 386331
13 18 201 42 234 181 169276
14 15 87 22 164 76 84529
15 2 9 2 22 9 10721
```

[F] [*The first hole of a three-prime cyclotomic polytope*](first-hole.md), §§1–2 for the two-axis framework, §4 for the signed upper witness.

### Appendix A. phase.js

```js
// node phase.js > phases.json
const gcd=(a,b)=>b?gcd(b,a%b):a;
const inv=Array.from({length:31},(_,x)=>{
  for(let y=1;y<31;y++) if(x*y%31===1)return y;
});
let out=[[],[]];
for(let d=2;d<=28;d++){
  const range=Array.from({length:d*d},(_,i)=>i);
  const A=range.map(i=>Math.floor(i/d)), B=range.map(i=>i%d);
  const C=range.map(i=>(A[i]-B[i]+d)%d);
  const pair=(x,y)=>((x+d)%d)*d+(y+d)%d;
  const diff=(i,j)=>pair(A[i]-A[j],B[i]-B[j]);
  const orbit=range.map(i=>{
    let list=[];
    for(let u=1;u<d;u++)if(gcd(u,d)===1){
      let x=u*A[i]%d, y=u*B[i]%d;
      for(let j=0;j<3;j++){
        list.push(pair(x,y),pair(y,x));
        [x,y]=[(y-x+d)%d,(d-x)%d];
      }
    }
    return list;
  });
  let low=orbit.map(v=>Math.min(...v));
  let mark=new Int16Array(3*d),a=[],b=[],c=[],row=[],seen=[],echelon=[];
  let v=[0,0,0,0,0];
  function full(){
    let h=0,n=0;
    for(let i=0;i<5;i++){
      let id=v[i],x=A[id],y=B[id]+d,z=C[id]+2*d;
      if(!mark[x])mark[x]=++h;
      if(!mark[y])mark[y]=++h;
      if(!mark[z])mark[z]=++h;
    }
    xloop: for(let i=0;i<5;i++){
      let x=A[v[i]];
      for(let j=0;j<i;j++)if(x===A[v[j]])continue xloop;
      yloop: for(let j=0;j<5;j++){
        let y=B[v[j]];
        for(let k=0;k<j;k++)if(y===B[v[k]])continue yloop;
        let z=(x-y+d)%d+2*d;
        if(mark[z]){a[n]=mark[x];b[n]=mark[y+d];c[n++]=mark[z];}
      }
    }
    mark.fill(0);
    if(n<h-2)return false;
    let rank=0;
    for(let i=3;i<=h;i++)seen[i]=false;
    for(let k=0;k<n;k++){
      for(let i=3;i<=h;i++)row[i]=0;
      row[a[k]]=1;row[b[k]]=row[c[k]]=-1;
      for(let i=3;i<=h;i++){
        let x=(row[i]+31)%31;
        if(!x)continue;
        if(!seen[i]){
          seen[i]=true;
          for(let j=i+1;j<=h;j++)echelon[i*16+j]=row[j]*inv[x]%31;
          if(++rank===h-2)return true;
          break;
        }
        for(let j=i+1;j<=h;j++)row[j]=(row[j]-x*echelon[i*16+j])%31;
      }
    }
    return false;
  }
  let classes=new Map();
  function test(){
    if(!full())return;
    let g=d;
    for(let i of v)g=gcd(g,gcd(A[i],B[i]));
    if(g!==1)return;
    let key=Infinity,rep;
    for(let i of v){
      let w=v.map(j=>orbit[diff(j,i)]);
      for(let j=0;j<w[0].length;j++){
        let z=w.map(a=>a[j]).sort((a,b)=>a-b);
        let k=z.reduce((u,x)=>1000*u+x,0);
        if(k<key){rep=z;key=k;}
      }
    }
    classes.set(key,rep);
  }
  function prime(i,start){
    if(i===5){test();return;}
    loop: for(let x=start;x<d*d;x++){
      for(let j=0;j<i;j++)
        if(x!==v[j] && low[diff(x,v[j])]<v[1])continue loop;
      v[i]=x;prime(i+1,x);
    }
  }
  function lift(w,h,i){
    if(i===5){test();return;}
    for(let x=Math.floor(w[i]/h);x<d;x+=h)
      for(let y=w[i]%h;y<d;y+=h){v[i]=pair(x,y);lift(w,h,i+1);}
  }
  let l=0;
  for(let p=2;p*p<=d;p++)if(d%p===0){l=p;break;}
  if(l===0){
    for(let i=1;i<d*d;i++)if(low[i]===i){v[1]=i;prime(2,0);}
  }else{
    for(let w of out[d/l])lift(w,d/l,1);
  }
  out[d]=[...classes.values()];
}
console.log(JSON.stringify(out));
```

### Appendix B. check.py

```python
# python check.py < phases.json
import json,sys
import numpy as np
from math import gcd,lcm
from itertools import product
from functools import lru_cache
from fractions import Fraction
from scipy.optimize import linprog

def canon(V,d):
    outs=[]
    for i,j in set(V):
        w=tuple(sorted(((a-i)%d,(b-j)%d) for a,b in V))
        for _ in range(3):
            outs.extend([w,tuple(sorted((b,a) for a,b in w))])
            w=tuple(sorted(((b-a)%d,(-a)%d) for a,b in w))
    return min(outs)
def phases(V,d):
    return sorted({canon([((j//d)*u%d,(j%d)*u%d) for j in v],d)
                   for v in V for u in range(1,d) if gcd(d,u)==1})
def lift(V):
    return (V[...,1:,1:]-V[...,:1,1:]-V[...,1:,:1]
            +V[...,:1,:1]).reshape(*V.shape[:-2],8)
def trees():
    cols=np.array([v for v in product(range(4),repeat=3) if sum(v)==3])
    ans=[]
    def rec(k,r,stack,n):
        if n+k>7:return
        if k==1:
            if n+np.count_nonzero(r)==7:ans.append(np.vstack([stack,r]).T)
            return
        for v in cols[(cols<=r).all(axis=1)]:
            rec(k-1,r-v,stack+[v],n+np.count_nonzero(v))
    rec(5,np.full(3,5),[],0)
    return np.array(ans,dtype=np.int64)

U=trees()
assert U.shape==(360,3,5)
W=np.zeros((360,3,5,8),dtype=np.int64)
W[:,1:,1:]=np.eye(8,dtype=np.int64).reshape(2,4,8)
for u,w in zip(U,W):
    rows={0};cols=set()
    for _ in range(8):
        for i,j in zip(*np.nonzero(u)):
            if i in rows and j not in cols:
                w[:,j]-=w[i,j].copy()
                cols.add(j)
            if j in cols and i not in rows:
                w[i]-=w[i,j].copy()
                rows.add(i)
    assert len(rows)==3 and len(cols)==5 and not w[u>0].any()
P=(1-U[:,1:,1:]).reshape(-1,8)
ROOT=np.vstack([np.zeros((1,8),int),lift(np.eye(15,dtype=int).reshape(15,3,5))])

def poscost(X):
    return (P@X.reshape(-1,8).T).max(axis=0).reshape(X.shape[:-1])
def upper():
    for r in (7,11):
        v=[(2,[0,1,2]),(1,[0,2] if r==7 else [0]),(0,[1])]
        v+=[(-1,[0])]*(0 if r==7 else 2)+[(-1,[1])]*(1 if r==7 else 2)
        v+=[(-1,[])]*(r-len(v))
        M=np.zeros((r,3,5),dtype=int)
        M[:,0,0]=M[:,1,1]=1
        for z,(i,J) in enumerate(v):
            if i>=0:M[z,i,:]^=1
            if J:M[z,:,J]^=1
        B=lift(M)
        assert not ((B-B[0])%2).any()
        X=(B-B[0])//2
        C=(X[:,None,:]-ROOT[None,:,:]).reshape(-1,8)
        D=poscost(X[:,None,:]-C[None,:,:]).sum(axis=0)
        assert M.sum()==2*(12 if r==7 else 17)
        assert D.min()*2==M.sum()+2
def positive(V,d):
    x=np.array(V,dtype=int)[1:].T.ravel()
    R=(W@x)%d
    c=R.sum(axis=(1,2))
    g=c.min()
    if 7*g>11*d:return 0
    B=lift(R)
    assert np.array_equal(c,poscost(B))
    if 2*g<3*d and not (d==2 and V==((0,0),)*3+((0,1),(1,0))):
        a=P@np.unique(B[c==g],axis=0).sum(axis=0)
        lo,hi=Fraction(-10**6),Fraction(10**6)
        ok=True
        for u,z in zip(a,c):
            if u==0:
                if 2*z<3*d:ok=False
            else:
                t=Fraction(int(3*d-2*z),int(2*u))
                if u>0:lo=max(lo,t)
                else:hi=min(hi,t)
        if not ok or lo>hi:
            assert d==3 and V==((0,0),(0,0),(0,1),(0,2),(1,0))
            assert np.min(2*(3*c+2*P[:,5]))>=9*d
    L=np.unique(B[c+6*g<=11*d],axis=0)
    cost=poscost(L);order=np.argsort(cost)
    X=(L[order]-L[0])//d;cost=cost[order]
    C=np.unique((X[:,None]-ROOT[None,:]).reshape(-1,8),axis=0)
    D=poscost(X[None,:]-C[:,None])
    def visit(n,i,s,Y):
        if n==0:
            assert d*min(Y)<s+d
            return 1
        a=0
        for j in range(i,len(X)):
            if s+n*cost[j]>11*d:break
            a+=visit(n-1,j,s+cost[j],Y+D[:,j])
        return a
    return visit(7,0,0,np.zeros(len(C),dtype=int))

def signedcost(X):
    R=X.reshape(-1,2,4)
    T=np.concatenate([R[:,:1],-R[:,1:],R[:,1:]-R[:,:1]],axis=1)
    T=np.sort(np.concatenate([T,np.zeros((*T.shape[:2],1),dtype=int)],axis=2),axis=2)
    a,b,c,d,e=T.sum(axis=1).T
    h=e+d-b-a+abs(c)
    assert not (h%2).any()
    return (h//2+np.maximum(0,b)+np.maximum(0,a)+np.maximum(0,-d)
            +np.maximum(0,-e)).reshape(X.shape[:-1])
@lru_cache(None)
def opts(d,a,b):
    al=[]
    for i in {0,a,b}:
        r=[(t-i)%d for t in (a,b,0)]
        for x,y,z in product(*[(t,t-d) if t else (0,) for t in r]):
            if sorted((x,y,z))[1]==0:
                al.append((abs(x)+abs(y)+abs(z),x-z,y-z))
    return sorted(set(al))
def signed(V,d):
    a,b=map(set,zip(*V));c={(x-y)%d for x,y in V}
    pairs=set(product(a,b))|{(i,(i-j)%d) for i in a for j in c}
    pairs|={((i+j)%d,i) for i in b for j in c}
    data=[]
    for i,j in pairs:
        al=[opts(d,(x-i)%d,(y-j)%d) for x,y in V]
        data.append((sum(z[0][0] for z in al),al))
    g=min(m for m,_ in data)
    assert g>=d
    if 7*g>11*d:return 0
    D=11*d-6*g
    S=[]
    for m,al in data:
        if m>D:continue
        al=[[x for x in l if x[0]<=D-m+l[0][0]] for l in al]
        S.extend(X for X in product(*al) if sum(v[0] for v in X)<=D)
    T=np.array(S,dtype=np.int64)
    L=(T[:,1:,1:]-T[:,:1,1:]).transpose(0,2,1).reshape(-1,8)
    L=np.unique(L,axis=0)
    vals=signedcost(L)
    assert g==min(vals) and not ((L-L[0])%d).any()
    for m in (7,15,20):
        M=L[20*(vals-g)<=m*d]
        A=d*signedcost((L[:,None]-M[None,:])//d)-vals[:,None]
        B=np.c_[A,d-vals,np.ones(len(L),int)]
        c0=np.r_[np.zeros(len(M),int),4*d,-7]
        c1=np.r_[np.ones(len(M),int),0,0]
        sol=linprog(c0,A_ub=B,b_ub=np.zeros(len(B)),
                    A_eq=c1[None,:],b_eq=[1],method='highs')
        if not sol.success:continue
        x=[Fraction(float(u)).limit_denominator(10000) for u in sol.x]
        H=lcm(*(u.denominator for u in x))
        z=[int(u*H) for u in x]
        if min(z)<0 or sum(z[:-2])!=H or 4*d*z[-2]-7*z[-1]>=d*H:continue
        if sum(z)*int(abs(B).max())>=2**62:continue
        if np.max(B@np.array(z,dtype=np.int64))<=0:return len(L)
    raise ValueError((V,d))
upper()
data=json.load(sys.stdin)
for d in range(2,29):
    V=phases(data[d],d)
    n=[positive(v,d) for v in V]
    m=[signed(v,d) for v in V]
    print(d,len(data[d]),len(V),sum(map(bool,n)),sum(n),sum(map(bool,m)),sum(m),flush=True)
```
