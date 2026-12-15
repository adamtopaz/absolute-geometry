#import "style.typ": *
#let satur=math.op("sat")
#let gen=math.op("gen")

= Jet contributions for real weights <ch-realjets>

#intro[An integral weight at a point is an order of pole. What local term should measure half a pole? The long-jet description gives a prescription. Average adjacent integral problems with one common rounding parameter for all the cuts at that point. An exact inequality for the degree lost under saturation will then give concavity for the resulting real problem.]

== From integral jets to real weights <sec-realjets>

We work in arity one. A finite filtration by saturated systems will mean a nested, left-continuous finite list of cuts of finite $b$, with full and zero end conditions. For now these are actual systems. Two representatives of a moving subspace can have different degrees, as in #xr("sec-generic-lattice").

For an integral finite $Z$ use $l_P (B,Z)$ and $L_P (F,Z)$ as in #xr("sec-long-jet"), using the jets of systems. All jet operations required there still hold. For instance the kernel of truncation $J_n (B) arrow.r J_d (B)$ for $0<=d<=n$ is $t^d J_(n-d)(B)$ under the coefficient identification. This follows by division at finite indices and passage to the increasing suprema. The proof of #xr("jet-limit") therefore applies. The first inequality of #xr("jet-contraction") now follows directly from #xr("degree-loss"), so #xr("jet-lipschitz") holds as well.

#defn([Rounding at a point],key:"rounded-jet")[
  For a real finite filtration $Z$ let $Z_theta$ have weight $floor(x+theta)$ at a step with weight $x$, for $0<=theta<1$. Use the same $theta$ throughout the filtration. Define
  $ l_P (B,Z)=integral_0^1 l_P (B,Z_theta) dif theta, quad
    L_P (F,Z)=integral_0^1 L_P (F,Z_theta) dif theta. $
]

These are finite sums. The lower-end subtraction for $F$ is consistent because $integral_0^1 floor(x+theta) dif theta=x$. In particular the full system contributes $av(Z)$ to $l_P$, and zero input contributes zero on every system.

#thm([Long jets for arbitrary weights],key:"long-real")[
  For a finite filtration by systems $F$ and any square-integrable input $Z$, we have
  $ L_P (F,Z)=lim_(n arrow.r infinity)
     frac(⟨J_n F,T_n (Z)⟩-⟨J_n F,T_n (0)⟩,n), $
  where for general $Z$ the left hand side is the continuous extension of #xr("rounded-jet"). Moreover
  $ abs(L_P (F,Z)-L_P (F,Z')-L_P (G,Z)+L_P (G,Z'))
        <= d_gen (F,G) d(Z,Z'). $
]

#proof[
  For a finite $Z$, the weights $x+j$ in $T_n (Z)$ become $floor(x+j+theta)=floor(x+theta)+j$ under rounding. The ordering of all these weights is preserved, with possible ties. The pairing with any fixed filtration is linear in the weights along a fixed chain by #xr("sec-grid"). Thus the expression at each $n$ is exactly the integral of its analogues for $Z_theta$. Only finitely many different rounded inputs occur. The integral formula follows from the integral-weight case.

  At fixed $n$ the mixed inequality holds for the normalized expression by the four-point argument of #xr("jet-lipschitz"). It is important to apply this estimate to the real weights before taking the limit. For fixed $F$ the expressions are thus Lipschitz in $Z$ with common constant $norm(F)$, by taking $G=0$. Approximation by finite filtrations proves convergence for every $Z$ and gives the claimed inequality.
]

In particular $L_P$ depends only on the class of a test filtration in the moving lattice. For a single system take the test $1_B$. Constant tests give the ordinary pairings for real weights, by rounding and continuity.

#ex([A nonintegral line])[
  Let $0<c<1$ and $Z=c 1_U$. The local term is
  $ l_P (B,Z)=c r(B(P) sect U). $
  Indeed the rounded input is zero or $1_U$. In the latter case with radius one, the two coefficient conditions are $U,W$. The second position contributes $r_B$, which cancels the subtracted term. Thus until the first full order has been reached only the fiber enters.
]

== Addition and intersection before completion <sec-before-completion>

At marked points $P_v$ take square-integrable inputs $Z_v$. Write
$ delta(B)=sum_v l_(P_v)(B,Z_v)-b(B). $
Use $B ∧ B'$ and $B ∨ B'$ for the saturated lattice operations of #xr("sec-sat-sum").

#thm([The degree comparison],key:"delta-supermodular")[
  On saturated systems of finite $b$ we have
  $ delta(B)+delta(B')<=delta(B ∧ B')+delta(B ∨ B'). $
  Also $b$ is submodular.
]

#proof[
  Put $M=B ∧ B'$ and $N=B ∨ B'$. First take integral finite inputs and fix a mark with radius $R$. Suppress the mark and write $J$ for its length-$2R$ jet operation. The inclusions
  $ J(M) subset.eq J(B) sect J(B'), quad J(B)+J(B') subset.eq J(N) $
  hold by construction. Intersect all four systems of jets with the allowed coefficient space $L_v$. The sum of the two ranks for $B,B'$ exceeds the sum for $M,N$ by at most
  $ r(J(B) sect J(B'))-r(J(M)). $
  Indeed the sum of the two intersections lies in $J(N) sect L_v$ and their meet exceeds $J(M) sect L_v$ by at most this amount. Subtracting the terms $R r_B$ and their counterparts has no effect on the comparison by modularity of generic ranks.

  Sum over the marks. By #xr("degree-loss") the total error is at most $b(B)+b(B')-b(M)-b(N)$. This proves the first assertion. The second was proved there as well. Average the first inequality for rounded inputs at the marks. The $b$ terms do not change, and #xr("rounded-jet") gives the assertion for finite real inputs. Finally use #xr("long-real") for square-integrable inputs.
]

#lem([Modularity of systems],key:"system-modular")[
  The lattice of actual saturated systems is modular. In particular the two-chain grid rule for sums and intersections is valid before identifying systems at distance zero.
]

#proof[
  Let $A<=C$. In each index intersect $satur(A+B)$ with $C$ one term of the directed supremum at a time. If $s$ is in the term for $h$ and in $C$, then $h s$ belongs to $C$ as well as to the sum $A+B$ in the higher index. There
  $ C sect (A+B)=A+(C sect B). $
  It follows that $s$ belongs to $satur(A+(C sect B))$. The reverse inclusion holds since $C$ is saturated. The argument uses only inclusions of distinguished subspaces at finite indices and continuity of intersection under directed suprema. For the two-chain assertion use the modular induction in #xr("integral-grid").
]

== Concavity on filtrations <sec-moving-concave>

For a finite filtration by systems set
$ b(F)=integral_RR b(F(s)) dif s, quad
  Delta(F)=sum_v L_(P_v)(F,Z_v)-b(F). $
This is the integral of $delta(F(s))$ after subtracting $1_(s<0) sum_v av(Z_v)$. Let $F_t$ be the filtration on the two-chain grid of $F,G$ with scores $(1-t)x_i+t y_j$, taking its cuts in the lattice of actual systems. Its image in the moving lattice is the geodesic from $F$ to $G$ at time $t$.

#cor([Concavity],key:"delta-concave")[
  For $0<=t<=1$,
  $ Delta(F_t)&>=(1-t)Delta(F)+t Delta(G), \
    b(F_t)&<=(1-t)b(F)+t b(G). $
]

#proof[
  On the grid of two chains of systems, both $delta$ and $-b$ give supermodular functions on the sets of cells by #xr("system-modular") and #xr("delta-supermodular"). Their weighted sums of increments are exactly $Delta$ and $-b$ on the assigned scores. The subtraction for negative thresholds accounts for the value at the full set, also if the minimum score is negative. Apply #xr("supermodular").
]

#prop([Integral data against all systems],key:"system-support")[
  For integral finite inputs write $H_E$ for the family constructed in #xr("ch-saturation"). Then
  $ Delta(F)<=⟨F,H_E⟩_gen $
  for every finite filtration of saturated systems of finite $b$. Equality holds for $F=H_E$.
]

#proof[
  For one system $B$ use $B_e sect A_e$ in place of the sections in #xr("moving-degree"). By the simultaneous jet property the image of $B_e$ in the allowed ambient jets approaches the sum of the individual jet spaces in rank distance. Intersecting with the allowed coefficient space is continuous. Since $r(B_e)=e r_B-b(B)+o(1)$, this gives
  $ r(B_e sect A_e)=(e-m)r_B+delta(B)+o(1). $
  At an ordinary point the kernel of evaluation is again given by division by $ell_P$. Sum the successive evaluation upper bounds as in #xr("slope-support") and take the limit in $e$. This gives $delta(B)<=⟨1_(B(P)),Y_P⟩$. Integrate for the finitely many cuts of $F$ and take the cofinite limit. Equality for $H_E$ follows from #xr("bundle-maximum").
]

#source[For the treatment by long jets see project 11, #raw("M17947.w318974"), #raw("M75561.w588048") and #raw("M74262.w169465"). The rounding formula expresses the limiting term by finitely many ordinary pole conditions. The supermodularity proof makes explicit the role of the total defect across distinct points.]

#problems[
#exercise([A different choice of radius])[
  Prove directly from the integer jet formula that the contribution is unchanged on enlarging the radius, using only the truncation and division identities for systems.
]

#exercise([A loss of one order])[
  Take two distinct lines in a trivial plane agreeing at one mark with contact order one. Compare the excesses in #xr("degree-loss") for lengths one and two. Why would it be incorrect to add both excesses for that one mark?
]
]
