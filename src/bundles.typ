#import "style.typ": *
#let E=$cal(E)$
#let SL=math.op("SL")
#let pr=$bb(P)^1$

= Bundles defined by filtrations <ch-bundles>

#intro[We now change the role of a filtration. Its weights will prescribe orders of poles and zeros of a section at a point of a curve. One filtration at each of several points gives a single vector bundle. The real rank on the coefficient spaces then measures its Euler characteristic, the degrees of the summands in its splitting and the jumps of its sections under reduction.]

== Local conditions on the projective line <sec-p1-local>

Let $K$ be an infinite field. Use a ranked linear geometry over $K$ with ambient object $W$ of rank one. The main examples will use $QQ$ and $Fbar_p$. In the representation of #xr("realization"), write $V$ for the vector space representing $W$. The distinguished subspaces of $V^n$ carry the real rank $r$. They are closed under the finite operations used to state linear conditions with witnesses.

We work on the ordinary scheme $C=pr_K$, with homogeneous coordinates $X,Y$. Its usual opens and vector bundles are available on the scheme side of #xr("ch-charts"). Take distinct $K$-points $P_1,...,P_k$. For each choose an invertible matrix $g_v$ with rows the linear forms $u_v,w_v$, so $u_v (P_v)=0$. A parameter at $P_v$ is $t_v=u_v slash w_v$.

#defn([A bundle with prescribed local orders],key:"flag-bundle")[
  At $P_v$ choose a filtration $Z_v$ on $W$ with integer weights in $[-R_v,R_v]$, $R_v$ a nonnegative integer. Set
  $ D_0=sum_v R_v P_v, quad m=sum_v R_v, quad
     Q=product_v u_v^(R_v). $
  Define $E$ as the subsheaf of $V$-valued rational functions regular away from the marked points and satisfying at $P_v$ the local condition
  $ E_(P_v)=sum_(i=-R_v)^(R_v) t_v^(-i) Z_v (i) otimes_K cal(O)_(C,P_v). $
  The regularity condition is imposed on the open set under consideration. The sum is taken inside $V otimes_K K(C)$.
]

Here $E_(P_v)$ denotes the stalk. We use $E|_P$ for a fiber. Replacing a parameter by a unit times that parameter leaves the stalk unchanged. The local condition is equivalent to requiring the Laurent coefficient of $t_v^j$ to lie in $Z_v (-j)$, with coefficients zero below order $-R_v$ and unrestricted from order $R_v$ onward. Indeed, multiplication by a regular scalar series preserves the conditions by nesting.

#prop([A bounded modification],key:"bundle-sandwich")[
  There are inclusions
  $ V otimes cal(O)_C (-D_0) subset.eq E subset.eq V otimes cal(O)_C (D_0). $
  The sheaf $E$ is locally free, possibly of infinite rank in the ordinary sense.
]

#proof[
  At one mark choose vector space complements $V_i$ in $Z_v (i)=V_i ⊕ Z_v (i+1)$. In a neighborhood with the other marks and the pole of $t_v$ removed, the sheaf is
  $ ⨁_(i=-R_v)^(R_v) t_v^(-i) V_i otimes_K cal(O)_C. $
  These summands are free in this neighborhood. The extreme exponents give the two inclusions. Away from the marks the sheaf is trivial.
]

We will use ordinary choices of complements only to prove identities. Such a complement need not be distinguished. To take a real rank, we will give intrinsic formulas in terms of the original subspaces and scalar matrices.

#ex([A single line])[
  If $Z_v$ has just one weight $a_v$, the modification is $V otimes cal(O)_C (sum_v a_v P_v)$. Positive weight allows a pole. Negative weight imposes vanishing. This fixes the sign of degree throughout this part.
]

== The section matrix <sec-p1-matrix>

Let $S_d=K[X,Y]_d$ be the space of homogeneous forms of degree $d$, with $S_d=0$ for $d<0$. For each $e>=0$ define
$ A_e=H^0 (C,E(e-m-1)). $
Multiplication by $Q$ identifies $A_e$ with a subspace of $V otimes S_(e-1)$, which we write in coordinates as $W^e$. Indeed multiplication identifies $cal(O)_C (D_0)$ with $cal(O)_C (m)$. In particular $A_0=0$. Here $e$ counts coefficients, so the polynomial degree is $e-1$.

For a form $s$ of degree $e-1$ use its unique expansion
$ s=sum_(j=0)^(e-1) s_(v j) u_v^j w_v^(e-1-j). $
Define $T_(v e)$ by keeping the first $2R_v$ coefficients of this expansion, adding zeros if necessary. Set
$ T_e=(T_(v e))_v, quad
   L_v=⨁_(0<=j<2R_v) Z_v (R_v-j), quad
   L=⨁_v L_v. $

#prop([Sections and jets],key:"sections-jets")[
  The section space and the first cohomology have the presentations
  $ A_e=T_e^(-1) L, quad
    H^1 (C,E(e-m-1)) iso W^(2m) slash (T_e W^e+L). $
  Thus $A_e$ is a distinguished subspace. The cohomology on the right is a subquotient in the abelian category of #xr("ch-realization").
]

#proof[
  At $P_v$, division by $Q$ and the chosen local frame of the twist amounts to multiplication by $t_v^(-R_v)$ times a unit. The unit has no effect on membership. This gives precisely the stated conditions on $s_(v j)$.

  Before imposing them, the ambient sheaf is $V otimes cal(O)_C (e-1)$. The quotient by the conditions is supported on the thickened points of lengths $2R_v$. Its global sections in these frames are $W^(2m) slash L$. The map on global sections is induced by $T_e$. The ambient first cohomology vanishes for $e>=0$. Indeed the two affine charts give the quotient of Laurent polynomials by the sum of the polynomials in $t$ and $t^(e-1)$ times the polynomials in $t^(-1)$. These span all Laurent monomials. The calculation works coefficientwise in $V$. The cohomology exact sequence proves the assertion.
]

In the one-variable notation obtained by putting $Y=1$, the matrix changing from the $v$-expansion to the original coefficients has column $j$ equal to the coefficient vector of
$ (g_(v,0 0) X+g_(v,0 1))^j (g_(v,10) X+g_(v,11))^(e-1-j). $
Thus $T_(v e)$ is truncation after the *inverse* of this matrix. For $g_v in SL_2 (ZZ)$ both matrices are integral. All entries of either have absolute value at most $(2H)^(e-1)$ if $e>=1$ and the entries of $g_v$ have absolute value at most $H$. Use the sum of absolute coefficients of each linear factor and the formula for the inverse of a two by two matrix.

== Riemann–Roch in real rank <sec-ranked-rr>

Define
$ mu_v=av(Z_v), quad mu=sum_v mu_v, quad
   h_e=r(A_e), quad b_e=r(H^1 (C,E(e-m-1))). $
The symbol $h_e$ denotes a rank. We continue to use $h(S)$ with a subspace argument for its arithmetic height.

#thm([Riemann–Roch and interpolation],key:"ranked-rr")[
  For all $e>=0$ one has
  $ h_e-b_e=e-m+mu. $
  For $e>=2m$ the map $T_e$ is onto and $b_e=0$. Its kernel consists of the multiples of $Q^2$. In particular,
  $ h_(2m)=m+mu. $
]

#proof[
  By summing the tail probabilities of each integer weight,
  $ r(L_v)=sum_(j=0)^(2R_v-1) r(Z_v (R_v-j))=R_v+mu_v. $
  The map from $W^e ⊕ L$ to $W^(2m)$ given by $(s,l) |-> T_e s-l$ has kernel isomorphic to $A_e$, by projection to $s$, and cokernel the indicated first cohomology. Rank-nullity gives the formula.

  A scalar form is in the kernel of $T_e$ precisely when it is divisible by $u_v^(2R_v)$ at every mark. The linear factors are pairwise relatively prime. Therefore the scalar kernel is $Q^2 S_(e-1-2m)$, of dimension $max(e-2m,0)$. For $e>=2m$ the scalar map has rank $2m$, and a scalar right inverse works in all coefficient spaces. This also proves the assertion about the kernel with coefficients in $W$.
]

#cor([Chinese remainders with flags],key:"flag-remainders")[
  At $e=2m$, the correspondence $s |-> T_e s$ identifies $A_e$ with $L$. At every $e>=2m$ there is a short exact sequence
  $ 0 arrow.r W^(e-2m) arrow.r^(Q^2) A_e arrow.r^(T_e) L arrow.r 0. $
]

#proof[
  Use #xr("ranked-rr") and the inverse image description of $A_e$.
]

== Evaluation away from the marks <sec-p1-evaluate>

For an unmarked point $P=(a:b)$ set $U_e (P)=ev_P A_e$, with $ev_P$ evaluation of the numerator in the given coordinates. A change of representative multiplies the values by a nonzero scalar. Write $ell_P=b X-a Y$ in this chapter.

#prop([Successive evaluations],key:"successive-eval")[
  The subspaces $U_e (P)$ increase with $e$. For $e>=1$ there is an exact sequence
  $ 0 arrow.r A_(e-1) arrow.r^(ell_P) A_e arrow.r^(ev_P) U_e (P) arrow.r 0. $
  Thus $q_e=r(U_e (P))=h_e-h_(e-1)$ is independent of $P$. It is one for $e>=2m+1$.
]

#proof[
  Multiplication by any linear form preserves the section conditions, and some form takes value one at $P$. A form vanishing at $P$ is divisible by $ell_P$. At every mark this factor is a unit in local frames, so division preserves the section conditions as well. Rank-nullity and #xr("ranked-rr") finish the proof.
]

#defn([The filtration at an ordinary point],key:"ordinary-filtration")[
  Define $Y_P$ by
  $ Y_P (s)=U_(e(s))(P), quad e(s)=max(0,m+1-ceil(s)). $
  This filtration has integral weights in $[-m,m]$ by #xr("successive-eval"). If the input cuts are finite rational questions over $QQ$, the same is true of every cut of $Y_P$ by #xr("sections-jets").
]

#ex([Independent conditions in a common decomposition])[
  Suppose $V=⨁_j V_j$ is a finite direct sum of distinguished subspaces and each filtration is given by weight $a_(v j)$ on $V_j$. The modification splits into the corresponding twists with degrees $sum_v a_(v j)$. Evaluation on $V_j$ is full as soon as $e-m-1+sum_v a_(v j)>=0$ and vanishes before then. Thus $Y_P$ has weights $sum_v a_(v j)$ in this decomposition. We will shortly see how to dispense with the hypothesis of a common decomposition.
]

#ex([Three lines and a moving cut])[
  Take $V=K^2$ with rank equal to half the dimension in every arity. At three distinct points choose three distinct lines $M_v$ in $V$. Give each line weight one and its quotient weight zero. Use $R_v=1$. The conditions on a numerator $s$ say precisely that $s(P_v) in M_v$.

  Now $A_1=0$. An element of $A_2$ is a two by two matrix carrying the directions $P_v$ into the prescribed lines. There is an invertible such matrix $g$, unique up to scalar, by the action of the projective linear group on triples. No matrix of rank one can work, since it kills at most one of the three directions and sends the others to the same line. Thus $A_2=K g$. Evaluation of quadratic forms at the three points is an isomorphism in each scalar coordinate. Hence $h_3=3 slash 2$, $q_2=1 slash 2$ and $q_3=1$.

  At an ordinary point $P$ the output has weights two and one. Its weight-two line is $g(P)$, varying with $P$. The ranks see fixed degrees while the actual subspaces recover the projectivity. In this example the answers at the three missing points are already suggested by the formula.
]

#source[In project 11 the frames and flags are #raw("M91655.v999155"). The coefficient change, evaluation and jet map are #raw("M75980.w741098"), #raw("w781849") and #raw("w194193"). The spaces $A_e$ and $L_v$ are #raw("M91655.w915440") and #raw("M96835.w022620"). Compare #raw("M49581.w086221"), #raw("w371211"), #raw("w872725") and #raw("w542641"). For the classical calculation on projective space see the #link("https://stacks.math.columbia.edu/tag/01XS")[Stacks Project, Tag 01XS].]

#problems[
#exercise([The two-point case])[
  Choose coordinates putting two marks at zero and infinity. Prove that $Y_P=Z_1 joinP Z_2$ in the original generic fiber at every unmarked point. Use the coefficient tests in the two opposite orders.
]

#exercise([Changing the radii])[
  Increase $R_v$ by one with $Z_v$ unchanged. Show that the new $A_(e+1)$ is $u_v A_e$ for $e>=0$, and that $Y_P$ is unchanged.
]
]
