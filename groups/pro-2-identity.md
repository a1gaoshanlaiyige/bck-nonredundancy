# A universal two-generator pro-2 identity for two-by-two congruence groups in mixed characteristic

*Research manuscript · 12 December 2026. Proposed proof, not externally refereed. No priority claim is made.* Its verification does not depend on any prior Gassner calculation, on a conjectural geometric construction, or on a word-search computation.

## Abstract

We construct a nonzero element of the free pro-2 group on two generators which vanishes on every pair of two-by-two matrices congruent to the identity over a complete local ring with residue characteristic two. The same construction gives a pro-\(p\) word for every prime \(p\). The word has nonzero integral Magnus term in degree six. The main step is an integer-coefficient approximation argument for universal rank-one perturbations. Three dihedral specializations and a characteristic-two differential describe the allowable first errors; a half-turn operation on ordinary words realizes them without dividing by two in the group. We use the argument only to interpolate one element in the centralizer of a commutator.

## 1. Statement and plan

Use \([g,h]=ghg^{-1}h^{-1}\) for a group commutator and \([U,V]=UV-VU\) for an algebra commutator. Let \(F=\langle x,y\rangle\) be free and \(\widehat F_p\) its pro-\(p\) completion. Put \(z=[x,y]\). The intended application is to the pro-\(p\) rings of [Ben-Ezra–Zelmanov, *On Pro-2 Identities of 2×2 Linear Groups*, arXiv:1910.05805v2, §§1–2](https://arxiv.org/pdf/1910.05805): commutative complete Noetherian local rings with finite residue field of characteristic \(p\). Their Theorem 1.2 treats characteristic two, and the paragraph following it distinguishes characteristic zero. We prove the following statement directly; no claim of literature priority is part of the proof.

**Theorem.** For every prime p there exists \(w_p\in\widehat F_p\) such that
\[
               \mathcal W_p=[z,w_p]\ne1,\qquad
    \mathcal W_p(g,h)=1\quad
    \text{for every }g,h\in I_2+M_2(\mathfrak m) .                     \tag{1}
\]
Here \((\Delta,\mathfrak m)\) is any pro-\(p\) ring as above, **including characteristic zero when \(p=2\)**. The same identity holds for every continuous homomorphism into the indicated group over a commutative local ring of residue characteristic p, separated and complete in its \(\mathfrak m\)-adic topology, whether or not the residue field is finite. For the expansion \(x\mapsto1+X,\ y\mapsto1+Y\) in noncommuting variables over \(\mathbf Z_p\), the first nonzero term of \(\mathcal W_p-1\) is
\[
              32\big[[X,Y],[X,[X,[X,Y]]]\big]                       \tag{2}
\]
in degree six. Thus this is a nontrivial pro-\(p\) identity, not an assertion of an ordinary finite group-word law.

In particular no nonabelian free pro-2 group embeds continuously into any of these two-by-two principal congruence groups. Below, the construction of a single sequence of ordinary commutator-subgroup words is independent of the prime. Passage to a cluster point is in the free pro-\(p\) group, not an assumption that the sequence converges in its lower central topology.

Here is the target for approximation. For a pair A,B of invertible two-by-two matrices near identity put
\[
        Z=[A,B],\qquad L_A=(\operatorname{tr}A)^2/\det A,\quad
        L_B=(\operatorname{tr}B)^2/\det B,\qquad f=(L_A-4)L_A L_B,
\]
\[
                     M=(I+fZ)(I+fZ^{-1})^{-1}.                       \tag{3}
\]
The expression is invariant under either scalar rescaling of the generators; it commutes with Z. Its determinant is one because \(Z,Z^{-1}\) have the same trace and determinant. The approximation assertion is that for two **generic** matrices \(I+\xi,I+\eta\), with eight independent commuting entries of \(\xi,\eta\), and every d, an ordinary word \(w_d\in[F,F]\) agrees with (3) through all degrees less than d, over **the integers**. §§2–7 prove the needed approximation in a three-parameter model, §8 transfers it to eight parameters without specializing any algebraic denominator in a residue ring, and §9 proves (1)–(2).

## 2. A filtered universal algebra

Take \(S=\mathbf Z[[X,Y,R]]\), here with **commuting** variables of weights 1,1,2. Use
\[
  a_0=\begin{pmatrix}X&1\\0&0\end{pmatrix},\qquad
  b_0=\begin{pmatrix}0&0\\R&Y\end{pmatrix},\qquad A=I+a_0,\quad B=I+b_0.
\]
In this model X and Y are traces of increments, unrelated to the noncommuting symbols of (2). The integral algebra is
\[
          \mathscr A=S I+S a_0+S b_0+S a_0 b_0,
       \qquad\text{basis weights }0,1,1,2.                           \tag{4}
\]
We use order in this filtration, with discrete integer coefficients. The identities
\[
       a_0^2=Xa_0,\quad b_0^2=Yb_0,\quad
       b_0a_0=Ya_0+Xb_0+(R-XY)I-a_0b_0
\]
prove multiplicativity. The four slots are independent over the fraction field: the row and column pairs in the two rank-one matrices are each independent and the two cross pairings have product \(R\ne0\), so the increments and their two ordered products span all matrices. The same argument works in every characteristic. The substitution
\[
 (X,Y,R)\mapsto(hX,hY,h^2R),\qquad
           N\mapsto\operatorname{diag}(h,1)\,N\,\operatorname{diag}(h^{-1},1)
                                                                        \tag{5}
\]
sends the two increments to \(h a_0,h b_0\), so its h-order is precisely the order in (4), with no hidden cancellation. Equivalently, on a matrix entry one adds 1 to its scalar weight in position 12, subtracts 1 in position 21, and uses the scalar weight on the diagonal. Completeness and inverses at positive order follow from (4). In particular (3) makes sense in this algebra.

The same multiplication table holds with \(a_0,b_0\) replaced by any two rank-at-most-one increments u,v, and \(X,Y,R\) by \(\operatorname{tr}u,\operatorname{tr}v,\operatorname{tr}(uv)\). This follows from Cayley–Hamilton and polarization. In any h-adic setting with \(u,v=O(h)\), this is an order-preserving substitution in the weak sense that order at least d maps to h-order at least d.

Write
\[
  U=a_0-XI/2,\qquad V=b_0-YI/2,\qquad
  a=2\operatorname{tr}(U^2)=X^2,\quad b=2\operatorname{tr}(V^2)=Y^2,\quad
  c=2\operatorname{tr}(UV)=2R-XY,
\]
\[
 C=[U,V]=\begin{pmatrix}R&Y\\-XR&-R\end{pmatrix},\quad
      \delta=(c^2-ab)/4=R(R-XY),\quad C^2=\delta I ,
\]
\[
 D=[U,C]=aV-cU,\quad E=[V,C]=cV-bU,\qquad
 G=(cD-aE)/2=-2\delta U,\quad H=(bD-cE)/2=-2\delta V .              \tag{6}
\]
These four latter matrices and C are integral. We shall take certain leading terms in characteristic zero and then check integrality in precisely these coordinates.

**Generic exponential convention.** When computing a first term of a word in the commutator subgroup, we may equivalently compute with \(A=e^{hU},B=e^{hV}\) and traceless generic matrices U,V, and substitute (6) in the answer. Indeed scalar normalization is immaterial in such words. In the test (5), divide \(I+h a_0,I+h b_0\) by the square roots of their determinants with constant term one. Their logarithms divided by h are traceless lifts of U,V. Any homogeneous coefficient of the generic exponential evaluation is a polynomial in the entries of the two traceless matrices. Vanishing after the substitution (6), for such an equivariant coefficient, implies generic vanishing: a generic traceless pair with distinct eigenvalues and no common eigenline is conjugate over an algebraic extension to one in (6). To see this, take as basis the eigenline of the first increment of eigenvalue X and the eigenline of the second of eigenvalue Y after shifting the traceless matrices by half an eigenvalue difference. They are independent, and both off-diagonal pairings are nonzero. Rescale the second vector to make the upper-right pairing one. This gives (6). Consequently the first nonzero generic term stays nonzero in (6), and higher corrections to the input logarithms cannot affect it. This comparison is only over characteristic zero for computing leading terms, never for specializing into \(\Delta\).

## 3. The possible first error

Throughout §§3–5 let
\[
                   N=M W^{-1},\qquad W\in [F,F](A,B),
\]
where W denotes an ordinary word evaluated in (4). Assume \(N\ne I\), and let \(Q\) be the first homogeneous piece of \(N-I\), of degree d. We need an upper bound for these first errors and then actual words producing them.

First we describe their rational span. Over the rational formal series normalize A,B by \((1+X)^{-1/2},(1+Y)^{-1/2}\). Denote the normalized traceless parts by \(\widetilde U,\widetilde V\), and use tildes on (6) for the corresponding trace and bracket expressions. Their initials are the untilded symbols. Over \(\mathscr Z=\mathbf Q[[\widetilde a,\widetilde b,\widetilde c]]\), the span of \(I,\widetilde U,\widetilde V,\widetilde C\) is an algebra. The span
\[
       \mathscr I=\mathscr Z\widetilde C+
                   \mathscr Z\widetilde D+\mathscr Z\widetilde E+
                   \mathscr Z\widetilde\delta I
\]
is a two-sided ideal killing commutators. For verification, omitting tildes, \(U^2=aI/4,\ V^2=bI/4,\ UV+VU=cI/2\);
\[
  UC=D/2,\quad VC=E/2,\quad UD=aC/2,\quad VE=bC/2,\quad
  VD=cC/2-\delta I,\quad UE=cC/2+\delta I .
\]
The C-products with U,V anticommute, and reversing the products with D,E negates their C terms. Also \(4\delta U=aE-cD,\ 4\delta V=cE-bD\). The normalized generators and inverses belong to the algebra, since the normalized scalar parts are \(\sqrt{1+\widetilde a/4}\) and \(\sqrt{1+\widetilde b/4}\). In a commutator-subgroup word all scalar normalizations cancel. Moreover \(L_A=4+\widetilde a,\ L_B=4+\widetilde b\). Thus \(N-I\in\mathscr I\), using (3) and completeness. The scalar generators have algebraically independent initials and the four displayed matrix directions are independent over the generic field, hence the ideal is closed and first terms are read in the corresponding untilded span. Determinant one gives trace zero in degree d, removing the scalar direction. In particular \(d\ge2\).

Let \(P_r=\mathbf Z[a,b]_r\) denote homogeneous polynomials of ordinary degree r, zero if \(r<0\). In each sum put \(r=j-1-2q\), and use only \(q\ge0,\ r\ge0\). Then Q is uniquely of the form
\[
\begin{array}{ll}
d=2j:\!
 &Q=\displaystyle\sum_q\delta^q C h_q,\quad
                              h_q\in P_r\oplus c P_{r-1},\\
d=2j+1:\!
 &Q=\displaystyle\sum_q\delta^q(Dp_q+E l_q+G f_q+H k_q),\\
 &\hspace{26mm}p_q,l_q\in P_r,\qquad f_q,k_q\in P_{r-1}.
\end{array}                                                          \tag{7}
\]
Over the rationals this follows by replacing \(c^2\) by \(ab+4\delta\) and \(cD,cE\) by \(2G+aE,\ bD-2H\).

Here is the integrality check for (7). Its displayed monomial directions are independent modulo each odd prime: \(X^2,Y^2,2R-XY\) are independent scalar variables there, the same basis conversion is invertible and C or D,E are generically independent as required. At 2,
\[
                 D=XC,\quad E=YC,\quad
                 G=\delta X I,\quad H=\delta Y I\pmod2.              \tag{8}
\]
The matrices C,I are independent over the generic field. The reductions of \(P_r\oplus cP_{r-1}\) give every binary form of degree \(2r\) without repetition of monomials, by separating even-even and odd-odd exponents. Similarly \(X p_q+Y l_q\) gives every binary form of degree \(2r+1\), and \(X f_q+Y k_q\) of degree \(2r-1\). The polynomial \(\delta=R(R+XY)\) modulo two is transcendental over \(\mathbf F_2(X,Y)\), so the powers do not mix. This proves independence also at 2. Clearing a least common denominator of the rational expression for the integral Q and reducing at any prime dividing it proves the assertion.

## 4. The binary differential and the three walls

Write a bar on the coefficients of (7) for their binary forms at \(a=X^2,b=Y^2,c=XY\) modulo two. Put \(g=XY(X+Y)\) in \(\mathbf F_2[X,Y]\). The restrictions needed on Q are:
\[
\begin{array}{ll}
 d\ \text{odd},\ q\ge0: & a\bar f_q+b\bar k_q=0;\\
 d\ \text{odd},\ q>0: & g\mid X\bar p_q+Y\bar l_q;\\
 d\ \text{even},\ q>0,\ r>0: &g\mid \bar h_q;\\
 d\ \text{even},\ q>0,\ r=0: &4\mid h_q .
\end{array}                                                          \tag{9}
\]

For the first restriction introduce the involution and diagonal matrix
\[
 \sigma(X,Y,R)=\left(\frac{-X}{1+X},\frac{-Y}{1+Y},
                       \frac{R}{(1+X)(1+Y)}\right),\qquad
                         J_0=\operatorname{diag}(-(1+X),1).
\]
One checks \(\sigma(A)=J_0 A^{-1}J_0^{-1}\), and likewise for B. Conjugation by C sends either generator to its inverse times its determinant, by anticommutation with its traceless part. Scalar factors cancel for W and Z, and f is fixed by \(\sigma\). Thus
\[
                      \sigma(N)=J_0 C N C^{-1} J_0^{-1}.             \tag{10}
\]
This equality can be cleared by \(C^2=\delta I\) and read modulo two since \(\delta\) remains nonzero. In odd degree write \(Q=C P+I T\) modulo two, with \(T=\sum_q\delta^{q+1}(X\bar f_q+Y\bar k_q)\) using (8). The next piece \(Q'\) of \(N-I\) is traceless as \(d+1<2d\). For traceless matrices in characteristic two one has \(CQ'-Q'C=\operatorname{tr}(CQ')I\); consequently \(CQ'C^{-1}-Q'\) is a multiple of C. The first correction of \(\sigma\) in the weight filtration is
\[
                \mathcal D=X^2\partial_X+Y^2\partial_Y+(X+Y)R\partial_R
\]
modulo two. Since C commutes with Q there, weight \(d+1\) in (10) gives \(\mathcal D Q-[\operatorname{diag}(X,0),Q]\) a multiple of C. But \(\mathcal D C-[\operatorname{diag}(X,0),C]=(X+Y)C\) and \(\mathcal D\delta=0\) by (6). Therefore \(\mathcal D T=0\); comparing powers of \(\delta\) proves the first line of (9).

For the other lines use the three specializations
\[
            (X,Y)=(-2,-2),\quad(-R,-2),\quad(-2,-R)                   \tag{11}
\]
over \(\mathbf Z_2[[R]]\) with weights 1 for 2 and 2 for R. The initial scalar ring is \(\mathbf F_2[T_0,R]\) with \(T_0\) the initial of 2. These evaluations converge and preserve a lower bound on weight. In each of them f is zero, since at least one generator is traceless. Hence \(N=W^{-1}\) there. In the first case A,B are involutions; in the second B and AB are projective involutions as \(\operatorname{tr}(AB)=0\); in the third A and AB are projective involutions. The commutator subgroup of a group generated by two involutions consists of even powers of their product, as is seen by reducing alternating words. The specialized matrices N are therefore respectively
\[
                  (AB)^{2m},\qquad A^{2m}(1-R)^{-m},
                                      \qquad B^{2m}(1-R)^{-m}          \tag{12}
\]
for some integers m, potentially different on each wall. The sign in the last two cases is fixed by determinant one and the diagonal at \(R=0\): the commutator word of triangular matrices has diagonal one there.

Let \(F_0=(N-I)_{11}\) on a wall. In the first case
\[
                 (AB)^2-I=
                  \begin{pmatrix}R^2-3R&2-R\\R(R-2)&-R\end{pmatrix}.
\]
Denote this displayed increment by K. Its square is divisible by R, and \(K(0)e_1=0\). Consequently \(K^{2i+1}e_1=(K^2)^iKe_1\) is divisible by \(R^{i+1}\), as are all higher powers applied to \(e_1\). Thus the coefficient of \(R^i\) in the first diagonal increment of its m-th power about identity uses only \(\binom m l\), \(1\le l\le2i\), also for negative m. The linear coefficient is \(-3m-4\binom m2=-m(2m+1)\). In the other two cases the diagonal increment is \((1-R)^{\pm m}-1\), of linear coefficient \(\mp m\). Since \(F_0\) has weight at least d, this gives \(v_2(m)\ge d-2\), with infinite valuation allowed. Consequently
\[
            v_2([R^i]F_0)\ \ge\ d-2-\lfloor\log_2(2i)\rfloor
                                  \qquad(i\ge1) .                    \tag{13}
\]
Use \(l\binom ml=m\binom{m-1}{l-1}\). For \(i\ge3\) the bound is strictly greater than \(d-2i\).

It follows that the degree-d initial of each specialized diagonal has R-degree at most two. That initial is obtained on Q by using \((X,Y)=(T_0,T_0),(0,T_0),(T_0,0)\) in characteristic two, respectively. Its form by (7)–(8) is
\[
             R\sum_q \big(R(R+XY)\big)^q H_q(X,Y),                   \tag{14}
\]
where \(H_q=\bar h_q\) or \(X\bar p_q+Y\bar l_q\). Indeed in odd degree the extra scalar contribution vanishes on these three directions by the first line of (9): \((\bar f_q,\bar k_q)=(b u_q,a u_q)\) and \(Xb+Ya=g\). A largest positive q with nonzero value in (14) would give R-degree \(2q+1>2\). Thus for positive q each form vanishes on all three binary projective directions, equivalent to divisibility by g. This proves the second and third lines and also the parity part of the last line.

## 5. One extra bit

In the last line of (9) put \(h=2q+1\ge3\), so \(d=2h\), and let \(p=h_q\). Work in the original diagonal series \(F=(N-I)_{11}\), before specializing. Its coefficient of \(R^h\) is p by (7). The coefficient of \(XY R^{h-1}\) is even: in the degree-d reduction (14), the coefficient p vanishes modulo two and the lower blocks have X,Y-degree at least four in their binary forms. Put
\[
                            u=[X R^h]F,\qquad v=[Y R^h]F.
\]
By (13) each **specialized** coefficient of \(R^h\) is divisible by four, since \(2h-2-\lfloor\log_2(2h)\rfloor\ge2\). On the first wall this says
\[
                          p-2u-2v=0\bmod4 .
\]
On the second wall a monomial \(X^iY^jR^l\) contributing modulo four has \(i+l=h,\ j\le1,\ i+j+2l\ge2h\); hence \(i\le j\). The sole extra possibility \(i=j=1\) gives zero by the preceding even-coefficient observation. Thus \(p-2v=0\bmod4\), and the third wall gives \(p-2u=0\bmod4\). Together these give \(4\mid p\), finishing (9). No inference about arbitrary powers of an element of a free group is being made from a projective specialization here.

## 6. Producing words: a half-turn with a moving axis

Use the generic exponential convention at the end of §2. Write again \(A=e^{hU},B=e^{hV},Z=[A,B]\). On the abstract free group let \(\tau\) invert each generator and put \(\varphi=\operatorname{Ad}_{xy}\tau\). For an ordinary word W define
\[
 \mathcal P(W)=W\,\varphi(W)\,\varphi^{-1}(W)\,W,\qquad
 R_q(W)=[z,\mathcal P^q(W)],\qquad
 S_q(W)=R_q(W)\varphi(R_q(W)).
\]
The superscript on \(\mathcal P\) means iteration, starting with \(\mathcal P^0(W)=W\).

**Half-turn lemma.** Let \(W\in[F,F]\) have order at least three in the exponential convention, and suppose \([z,W]-I\) starts with \(h^{e+2}H_0\ne0\). Then \(e\ge3\) and the R and S words have respective leading terms
\[
       h^{e+2+4q}(-\delta)^q H_0,\qquad
       h^{e+4+4q}(-\delta)^q(-[C,H_0]/2) .                           \tag{15}
\]

For proof let \(Z_0=h^{-2}(Z-\operatorname{tr}(Z)I/2)=C+O(h)\). Split the matrix algebra over the generic characteristic-zero power series ring into the two-dimensional centralizer \(\mathcal L=\langle I,Z_0\rangle\) and its trace-orthogonal complement \(\mathcal K\), the traceless matrices anticommuting with \(Z_0\). These projections do not decrease order, since the trace pairing on \(\mathcal L\) is unimodular over the power series ring with generic coefficient field, by \(\delta\ne0\). Products of two transverse factors are central, mixed products are transverse, and \(L K=K\operatorname{adj}(L)\) for \(L\in\mathcal L,K\in\mathcal K\).

Since C anticommutes with U,V, \(\varphi\) acts on evaluations by conjugation with \(T=ABC\). We have \(T^2=\delta Z,\ \det T=-\delta\), hence \(T\in\mathcal L\) and
\[
              \varphi K=-KZ^{-1},\quad \varphi^{-1}K=-KZ,\qquad
                  \operatorname{tr}Z-2=h^4\delta+O(h^5).
\]
For the last equality use \(Z-I=h^2 C+O(h^3)\) and \(\operatorname{tr}Z-2=-\det(Z-I)\).

Write \(W=I+L+K\) in this splitting. Then \(L=O(h^4)\): the cubic part, if present, lies in the span of D,E and is perpendicular to \(I,C\), as follows by expanding the commutator-subgroup word through degree three or by the normalized ideal of §3. Let \(K=h^eK_e+O(h^{e+1})\) with \(K_e\ne0,\ e\ge3\); it cannot vanish identically because \([z,W]\ne1\) on evaluation. The transverse perturbations in the four factors of \(\mathcal P(W)\) are \(K,-KZ^{-1},-KZ,K\). They sum to \((2-\operatorname{tr}Z)K\). In quadratic terms with one L and one transverse factor, replacing these by \(K,-K,-K,K\) costs \(O(h^{e+6})\). The coefficients of \(KL,LK\) vanish respectively by \(3-2-1=0\) and \(-1-2+3=0\). Terms with one transverse perturbation and at least two L's have order at least \(e+8\); those with three transverse perturbations have order \(3e\ge e+6\). The other terms are central. Therefore the new transverse part starts with \(-h^{e+4}\delta K_e\), and the central perturbation still has order at least four. Iteration proves the corresponding assertion after q steps.

Put \(m=e+4q,\ W'=\mathcal P^q(W)\), with transverse part \(K'\). Direct subtraction gives
\[
                      R_q(W)-I=K'(Z^{-2}-I)(W')^{-1}.
\]
The factor before the inverse is transverse of order \(m+2\); its initial is \((-\delta)^q[C,K_e]\). The inverse has central part \(I+O(h^4)\) and transverse part of order at least m. In particular the central perturbation of \(R_q\) has order at least \(2m+2\). This proves the first formula of (15), including \(H_0=[C,K_e]\ne0\) since \([C,[C,K_e]]=4\delta K_e\). In \(S_q\) the linear transverse sum is the transverse perturbation of \(R_q\) multiplied on the right by \(I-Z^{-1}=h^2 C+O(h^3)\). The linear central sum has order at least \(2m+2>m+4\), the quadratic terms at least \(2m+4\). Hence the initial is \((-\delta)^q H_0 C=(-\delta)^q(-[C,H_0]/2)\) as asserted. In particular the factor one half in (15) costs no division in the group.

## 7. Producing all the first errors

The target here is precise: for every Q in (7) satisfying (9), there is an **ordinary word** of the commutator subgroup whose evaluation agrees with \(I+Q\) through degree d. We use the additive group of d-th pieces of words congruent to identity below d. Products and inverses realize integral combinations and group commutators realize brackets in the summed order. Multiplication by an arbitrary scalar polynomial is not a group operation, so we specify every multiplier.

First, the \(q=0\) terms C or D,E with arbitrary coefficients in \(\mathbf Z[a,b,c]\) of the right degree are obtained by iterated brackets: two successive outer brackets on C yield \(aC,bC,cC\), and one last bracket yields D or E. For any monomial t in \(a,b,c\) take a word with initial \(Dt\) or \(Et\). Apply (15) using
\[
            [C,D]=2G,\quad[C,E]=2H,\qquad
            [C,G]=2\delta D,\quad[C,H]=2\delta E .
\]
Up to signs the available initials now include
\[
          2\delta^q Gt,\quad 2\delta^q Ht,\qquad
                 2\delta^{q+1}Dt,\quad 2\delta^{q+1}Et.               \tag{16}
\]
These cover all even coefficients in the odd-degree blocks. Bracket the latter two with U or V to get \(2\delta^{q+1}Ct'\) for every positive-degree monomial \(t'\) in \(a,b,c\). For the pure top degree where \(t'=1\), use \([V,G]=2\delta C\) in (16) to get \(4\delta^{q+1}C\).

It remains to obtain the allowed binary residues. Start with \(W=[x,[y,z]]\), then allow successive replacements by either \([x,[x,W]]\) or \([y,[y,W]]\). At its even order \(l\ge4\) write
\[
       \log W=h^l p C+h^{l+1}(\alpha D+\beta E)+O(h^{l+2}),
             \qquad \mu=2\alpha-p,\quad\nu=2\beta-p.
\]
For the starting word \(p=c,\ \alpha=b+c,\ \beta=0\). Indeed
\(\log Z=h^2 C+h^3(D+E)/2+O(h^4)\). If \(L=O(h^r),\ r\ge2\), then through order \(r+2\) the logarithm of \([e^{hU},e^L]\) equals \(h[U,L]+h^2[U,[U,L]]/2\), since the first neglected mixed term has order at least \(2r+1>r+2\); likewise with V. Applying this twice yields the starting coefficients and the recursions
\[
\begin{array}{lll}
 x:\ p'=ap,&\mu'=a\mu+c\nu+(2a+c)p,&\nu'=-ap,\\
 y:\ p'=bp,&\mu'=-bp,&\nu'=c\mu+b\nu+(2b+c)p .
\end{array}
\]
In particular \(p,\mu,\nu\) are integral polynomials in \(a,b,c\). The commutator \([z,W]\) has no term in degree \(l+2\), and its degree-\((l+3)\) term is
\[
                  H_0=G\mu+H\nu,
\]
by bracketing the displayed logarithms. Modulo two, \(X\bar\mu+Y\bar\nu=g\) initially; the first recursion multiplies it by a and the second by b, using \(Xc=Ya,\ Yc=Xb\). After i and k uses of these recursions it equals \(g a^i b^k\). Thus \(H_0\ne0\) by (8), and (15) realizes
\[
                   \delta^q(G\mu+H\nu),\qquad
                  \delta^{q+1}(D\mu+E\nu)                           \tag{17}
\]
up to signs.

The first terms of (17) modulo two give \(\delta^{q+1}g a^i b^k I\), precisely the allowed scalar residues in (8) by the first line of (9). The second terms give \(\delta^{q+1}g a^i b^k C\). Applying also the pair of brackets \([U,[V,-]]\) multiplies this last residue by \(XY\) by (8); explicitly one uses the integral increments \(a_0,b_0\) when bracketing, whose scalar parts have no effect. Thus at any positive block index \(q'=q+1\) we obtain all admissible odd D,E residues, since every homogeneous binary form of the even degree \(2r-2\) is a sum of a polynomial in \(X^2,Y^2\) and \(XY\) times such a polynomial. A further bracket with U or V multiplies the residue by X or Y and supplies all even-degree C residues \(g\mathbf F_2[X,Y]_{2r-3}\) when \(r\ge2\). At lower r the corresponding binary residue is zero by (9). Each statement about a residue is in the full leading matrix modulo two, so it distinguishes all coefficient slots by §3.

Subtract the realized residues using actual words. To justify that the possible remaining pure top coefficient is still a multiple of **four**, note that §§3–5 apply to every commutator-subgroup word as well: take \(M=I\) in those proofs, which used only membership in the normalized ideal, (10), determinant one and trivial restriction of M to (11). Thus the words just used satisfy all of (9), including the last bit. Now (16) and the other integral multiples already obtained finish the realization of Q.

Starting with \(W=I\) and the fixed M of (3), successively cancel the first nonzero term of \(M W^{-1}\) by multiplying W on the **left** by such a realizing word. This increases the order each time. For any prescribed d only finitely many corrections are needed, proving approximation in (4) at all depths. No convergence of the correcting words themselves has been assumed.

## 8. From rank-one increments to the actual mixed-characteristic universal pair

Write \(\xi,\eta\) for independent generic two-by-two matrices with eight commuting indeterminates. For each fixed d let \(w_d\) be an approximating ordinary word proved to exist at the end of §7. We claim
\[
  w_d(I+\xi,I+\eta)-M(I+\xi,I+\eta)
                       \ \in\ (\xi,\eta)^d M_2(\mathbf Z[[\xi,\eta]]) .    \tag{18}
\]
In this formula the ideal is generated by the eight entries. Both sides of the difference have integer series: inverses of the input determinants have constant one and \(f\) has zero constant term.

Now work **only for comparison** over an algebraic closure of the field of rational functions over \(\mathbf Q\) in these eight indeterminates, with an additional formal variable h. Choose one eigenvalue \(\lambda\) of \(\xi\) and one eigenvalue \(\mu\) of \(\eta\). Set
\[
      I+u=\frac{I+h\xi}{1+h\lambda},\qquad
      I+v=\frac{I+h\eta}{1+h\mu}.
\]
The increments u,v have h-order at least one and rank at most one. Both the commutator-subgroup word and (3) are unchanged by these scalar rescalings. Substitute u,v in (4) by the rule of §2, which respects every multiplication and takes order d to order at least d; it preserves traces on the four basis elements and determinants by the rank-one formulas. We obtain
\[
              w_d(I+h\xi,I+h\eta)-M(I+h\xi,I+h\eta)=O(h^d).
\]
The coefficient of each \(h^j,\ j<d\), computed before scalar normalization, is a polynomial with integer coefficients in the eight independent variables. Its equality to zero in the comparison field means that polynomial is identically zero over the integers. This proves (18). **No** eigenvalue, root, division by two, or rational coefficient is specialized in a residue ring. In particular (18) holds with the same \(w_d\) for every prime.

## 9. Compactness, the law and its nonzero term

Take the complete local ring \(R_p=\mathbf Z_p[[\xi,\eta]]\) with maximal ideal \(\mathfrak n=(p,\xi,\eta)\). The group \(I+M_2(\mathfrak n)\) is pro-\(p\): modulo consecutive powers of \(\mathfrak n\) its kernels embed into finite additive p-groups. There is a continuous homomorphism from \(\widehat F_p\) sending the generators to \(I+\xi,I+\eta\). The sequence \(w_d\) has a convergent subsequence in the free pro-\(p\) group, since it is compact metrizable (two generators give only countably many maps to finite groups). Alternatively take a convergent subnet. Denote the limit by \(w_p\). Equation (18) implies convergence of the full sequence of images to M because \((\xi,\eta)^d\subseteq\mathfrak n^d\). Thus \(w_p\) maps to M, which commutes with Z. The word \(\mathcal W_p=[z,w_p]\) is killed by the universal representation.

For a pro-\(p\) ring \((\Delta,\mathfrak m)\) as in §1 and any two input matrices congruent to identity modulo \(\mathfrak m\), specialize the generic increments to the input increments. There is a continuous map \(R_p\to\Delta\) because \(p\in\mathfrak m\) and \(\Delta\) is separated and complete. The composed homomorphism is the required pair evaluation by agreement on free generators. The same reasoning applies to any given continuous homomorphism in the more general case of §1, using density of the word subgroup and Hausdorffness. This gives the vanishing in (1).

Finally, this cluster point cannot give a trivial commutator in the free pro-\(p\) group. We provide details that also work when the **leading coefficient is divisible by p**. For the universal pair \(I+h\xi,I+h\eta\), put
\[
  C=[\xi,\eta],\qquad a=(\operatorname{tr}\xi)^2-4\det\xi .
\]
Then \(L_A-4=h^2 a+O(h^3)\), \(f=16h^2 a+O(h^3)\), \(Z-I=h^2 C+O(h^3)\), so
\[
               M-I=32 h^4 a C+O(h^5),\qquad
                        aC=[\xi,[\xi,C]] .                           \tag{19}
\]
For every \(d\ge5\), (18) therefore forces, in the ordinary free group,
\[
                      w_d\equiv[x,[x,z]]^{32}\pmod{\gamma_5 F}.     \tag{20}
\]
Indeed the second lower central quotient is generated by z, whose second initial C is nonzero. The third is generated by \([x,z],[y,z]\), with independent initials D,E. The fourth is generated by \([x,[x,z]],[x,[y,z]],[y,[y,z]]\), since the two mixed terms agree modulo \(\gamma_5\) by Jacobi; their initials are \(aC,cC,bC\) as in (6), linearly independent over \(\mathbf Q\). Generation follows by commutator bilinearity on the lower central quotients, or by collecting simple brackets. Their independence can be checked on the specialization (6), so there are no omitted cancellations. Applying these facts in orders two, three and four proves (20).

Use now the noncommuting Magnus substitution \(x\mapsto1+X,\ y\mapsto1+Y\) over \(\mathbf Z_p\) truncated above degree six. It extends continuously to \(\widehat F_p\) since reduction also modulo \(p^m\) gives finite p-groups, by the filtration by powers of the nilpotent variable ideal. A commutator of orders r,s starts with the algebra bracket in order \(r+s\), and a word of \(\gamma_l F\) has no terms of positive degree below l. Thus (20) gives (2) for all \([z,w_d]\) with \(d\ge5\), and by continuity also for \([z,w_p]\). With lexicographic order \(X>Y\), the leading word in the bracket in (2) is \(XXXYXY\) with coefficient \(-1\). The resulting coefficient \(-32\) is nonzero in \(\mathbf Z_p\), including at p equal to two (one can already use reduction modulo 64 for that prime). No injectivity theorem for Magnus expansions is needed to infer nontriviality from this coefficient. This completes the proof.

## Scope

The construction gives an identity in two variables in dimension two. It does not prove nonlinearity in arbitrary dimension, and no sequence of discrete nontrivial words is claimed to vanish identically on all these groups. The use of the three dihedral evaluations is entirely in the approximation step over the integers. It is not an extrapolation from characteristic two to mixed characteristic by coefficient lifting.
