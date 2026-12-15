#import "style.typ": *
#let gen=math.op("gen")

= A parabolic example with three points <ch-parabolic>

#intro[Integral orders give a modification of a vector bundle. Fractional parts refine its fibers by weighted flags. We make this interpretation precise for the ordinary line, then compute the solution of a three-point problem as the weights vary. It gives an example in which passage to the perfect line changes the answer.]

== The fractional part of the degree <sec-parabolic>

For the moment take $V$ finite-dimensional with rank equal to ordinary dimension divided by $dim V$. Use ordinary levels. Consider finite real weights $x$ at a mark with parameter $t$. Split the single local chain as a vector space into pieces $V_x$ of weight $x$, suppressing pieces of zero dimension. Put
$ M_0=⨁_x t^(-floor(x)) V_x otimes cal(O) $
in the meromorphic fiber. Here $cal(O)$ is the local ring. For $0<u<1$ take $M(u)$ by rounding $x$ to $floor(x+1-u)$. Then
$ M_0 subset.eq M(u) subset.eq t^(-1) M_0, quad
   U(u)=t M(u) slash t M_0 subset.eq M_0 slash t M_0. $
Thus $U(u)$ is the decreasing filtration on this fiber given by the fractional parts $x-floor(x)$. All the lattices are given intrinsically by the original cuts using #xr("flag-bundle"). This is the description by a bundle and weighted flags usually called a parabolic bundle, with positive weights in our degree convention.

Let $B$ be a test subbundle of the trivial bundle. Intersect the meromorphic subspace $B_eta$ with $M_0$ to give $N_0$. Its fiber $overline(N)_0$ is a subspace of the fiber of $M_0$, since the quotient is torsion free over the local ring.

#prop([The induced parabolic degree],key:"parabolic-degree")[
  For the ordinary construction the local term is
  $ l_P (B,Z)=l_P (B,floor(Z))+integral_0^1
     r(overline(N)_0 sect U(u)) dif u. $
  Thus $Delta_Z (B)$ on an actual test subbundle, interpreted as the test $1_B$, is the degree of its induced modification plus the usual weighted contribution of the induced flags, in normalized rank.
]

#proof[
  Write $N(u)=B_eta sect M(u)$. Multiplication by $t$ identifies $N(u) slash N_0$ with the intersection $overline(N)_0 sect U(u)$. Indeed a vector of $N_0$ mapping into $U(u)$ already lies in $t M(u)$, since $t M_0 subset.eq t M(u)$. Division by $t$ gives a vector of $N(u)$.

  At any common radius $R$ the integral local term for a lattice $M$ equals the normalized length of $(B_eta sect M)$ over $t^R B$ minus $R r_B$. To see this multiply by $t^R$ and reduce modulo $t^(2R)$. The image is exactly the intersection of the allowed coefficient space with the length-$2R$ jets of $B$, by the coefficient test. The difference of the two local terms for $M(u)$ and $M_0$ therefore equals the indicated fiber rank. Integrate and apply #xr("rounded-jet"). The assertion about global degree now follows from #xr("moving-degree") and #xr("cost-preserved").
]

== Three equal weights <sec-third-lines>

Take $V=K^2$ and use normalized rank, so a line has rank $1 slash 2$. Prescribe distinct directions $M_1,M_2,M_3$ at distinct points $P_1,P_2,P_3$. Let $g$ be the projectivity with $g(P_i)=M_i$. Let $B$ be the moving line $P |-> g(P)$. It is a copy of $cal(O)(-1)$ in the trivial plane, and $b(B)=1 slash 2$ since its sections of index $f>=1$ are the multiples of a linear column by forms of degree $f-2$.

At each mark the input is $Z_i=c 1_(M_i)$ with $0<=c<=1$. Put
$ mu=3c slash 2, quad d=(3c-2)_+. $

#thm([A change at weight two thirds],key:"three-ordinary")[
  In the ordinary construction the solution is scalar of weight $mu$ if $c<=2 slash 3$. If $c>2 slash 3$ it has weight $3c-1$ on the moving line $B$ and weight one on the quotient. Equivalently the two weights are $mu+d slash 2$ and $mu-d slash 2$.
]

#proof[
  Denote the proposed filtration by $H$. We verify the supporting inequality in #xr("real-solution") first against indicator tests of actual systems $A$. At rank zero the assertion is immediate. At rank one the fibers are full and $delta(A)<=mu$. In the remaining case $r_A=1 slash 2$. Put
  $ n(A)=card braces(i:A(P_i)=M_i). $
  By the example in #xr("long-real") and the integral endpoint formula,
  $ delta(A)=c n(A) slash 2-b(A). $
  If $b(A)=0$, then $r(A_1)=1 slash 2$ by #xr("system-degree"). Constant sections therefore give a fixed line at all points, so $n(A)<=1$.

  All positive costs are at least $1 slash 2$ because each term in the defining supremum is a half integer. If $c<=2 slash 3$, this gives
  $ delta(A)<=max(c slash 2,3c slash 2-1 slash 2)<=mu slash 2, $
  as required for the scalar solution.

  Suppose $c>2 slash 3$. If the family is $B$, the required upper bound is $(3c-1) slash 2$, which is attained by the representative just described. For any other family the generic pairing of $1_A$ with $H$ is $1 slash 2$. Indeed the infimum of the intersection rank with $B$ is zero. The inequality follows for a constant line, for $n(A)<=2$ and positive cost, or for $b(A)>=1$.

  The only remaining possibility is $n(A)=3$ and $b(A)=1 slash 2$. Then $r(A_2)>=1 slash 2$. A nonzero vector-valued linear form in $A_2$ cannot have a zero, since division at a zero would give a constant line in all fibers. Its matrix is therefore invertible, and it gives the projectivity $g$ by the three conditions. This is the family $B$ already treated.

  Integrate the indicator inequalities on a finite test and pass to arbitrary tests by #xr("cost-recovery"). Equality holds on every cut of $H$, by using the full bundle, the zero bundle and, when needed, the line $B$. This proves the characterization.
]

#ex([The distribution as the weights increase])[
  #set text(size:10pt)
  #align(center)[
    #table(columns:(1fr,1fr,1fr,1.4fr),stroke:none,inset:(x:4pt,y:5pt),align:center,
      table.hline(stroke:0.6pt+rule),
      [Input $c$],[Lower slope],[Upper slope],[Cost $overline(b)(H)$],
      table.hline(stroke:0.4pt+rule),
      [$1 slash 2$],[$3 slash 4$],[$3 slash 4$],[$0$],
      [$2 slash 3$],[$1$],[$1$],[$0$],
      [$5 slash 6$],[$1$],[$3 slash 2$],[$1 slash 4$],
      [$1$],[$1$],[$2$],[$1 slash 2$],
      table.hline(stroke:0.6pt+rule),
    )
  ]
  The sum of the two slopes is always $3c$. The cost is half their difference. At $c=1$ this recovers the three-line calculation of #xr("sec-p1-evaluate").
]

== The same points on the perfect line <sec-third-perfect>

#prop([A fractional moving line],key:"three-perfect")[
  Suppose $K$ is infinite and perfect of characteristic $p>0$ and take $c=1 slash p$. On the perfect line the two slopes are $2 slash p$ and $1 slash p$. The larger is carried by the family
  $ P |-> h(P^(1 slash p)), $
  where $h$ is the unique projectivity carrying $P_i^(1 slash p)$ to $M_i$. Its normalized line cost is $1 slash (2p)$.
]

#proof[
  Apply #xr("recover-bundle") at level $p$. The inputs there have weight one on the three chosen directions. The computation of #xr("sec-p1-evaluate") gives the two slopes at that level and the moving line. Divide by $p$ and apply #xr("cost-preserved") to the line.
]

For every prime, $1 slash p<=2 slash 3$. At precisely these weights the ordinary solution is therefore scalar. The perfected geometry permits a line of smaller positive degree cost, obtained by adjoining a root of the coordinate. Both answers satisfy the same mean formula.

#source[For the classical conventions in rank two see Han-Bom Moon and Sang-Bum Yoo, #link("https://arxiv.org/pdf/1409.6263#page=3")[_Birational geometry of the moduli space of rank 2 parabolic vector bundles on a rational curve_], §2. Our ranks and degrees in the example are divided by two. The calculation of the two solutions above uses the variational characterization.]

#problems[
#exercise([Unequal weights])[
  Give the three lines weights $0<=c_i<=1$. Determine when a fixed line has greater induced degree per unit rank than the whole bundle. Do the same for the moving line $B$ and show that the two strict inequalities cannot occur simultaneously.
]

#exercise([Collision of directions])[
  Repeat #xr("three-ordinary") when $M_1=M_2$ differs from $M_3$. Check your answer using the two common summands in the plane.
]
]
