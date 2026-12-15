#import "style.typ": *
#let SL=math.op("SL")
#let budget=$cal(B)$

= Heights and jumps of sections <ch-sectionheight>

#intro[What does an increase in the number of solutions of a system of linear equations modulo a prime tell us about a bundle? For a marked line we can count all the extra sections in a finite range of twists. Twice this count is the increase in the second moment of the slopes. The same count bounds movement of the actual subspaces in every ordinary fiber. A single height estimate makes these quantities summable over the primes.]

== The integral equations <sec-section-height>

Return to the frames and local conditions of #xr("flag-bundle"). We work over $QQ$, take $g_v in SL_2 (ZZ)$ with entries of absolute value at most $H>=1$ and assume that all the input cuts are finite rational questions. Use the notation
$ m=sum_v R_v, quad mu=sum_v av(Z_v), quad
  budget_nu=sum_v D_nu (Z_v), quad budget=sum_v D(Z_v). $
Here $D=D_emptyset$ is the integral of the unmodified height. In particular $budget>=0$. When $m=0$ all flags have weight zero and every output flag has weight zero. Terms of the form $m^2 log(2H m)$ are then understood to vanish.

For $e>=1$ consider the integral matrix on a specified subspace
$ G_e: S_e=W^e ⊕ L arrow.r W^(2m), quad
       (s,y) |-> T_e s-y. $
Recall from #xr("sections-jets") that $L$ lists all the allowed jet coefficients, and $T_e$ extracts the jets. Put $J_e=G_e S_e$. In formulas for the index of $G_e$ we suppress $S_e$.

#thm([Height of a space of sections],key:"section-height")[
  For every modification $nu$,
  $ h_nu (A_e)+h_nu (J_e)+I^nu (G_e)
     <= budget_nu+2m ((e-1) log(2H)+log(e+2)). $
  For $e>=2m$ the middle term vanishes. In the original model, for $1<=e<=2m+1$,
  $ h(A_e)+I(G_e) <= budget+10m^2 log(2H m). $
]

#proof[
  The enumeration of the jet coefficients gives $h_nu (L)=budget_nu$. Indeed the cuts for mark $v$ run through the integers from $1-R_v$ to $R_v$, each accounting for an interval of length one. As $h_nu (W^e)=0$ this also gives the height of $S_e$.

  The kernel of $G_e$ is the graph of $T_e$ on $A_e$. Projection onto the first factor has nonpositive discrepancy and nonnegative modified index. Thus the kernel height is at least $h_nu (A_e)$. By #xr("sec-p1-matrix") each output row has absolute sum at most $e(2H)^(e-1)+1$. Use #xr("error-chain") and the row bound of #xr("sec-map-error") with scale $(2H)^(e-1)$ and image rank at most $2m$.

  When $e>=2m$, #xr("ranked-rr") gives $J_e=W^(2m)$. For arbitrary $e$ in the original model we can drop $h(J_e)>=0$. If $m>=1$ and $e<=2m+1$ use $e-1<=2m$ and $e+2<=2m+3<=(2m)^3$. For $m=0$ the section space is full.
]

In particular for $e>=max(2m,1)$ the modified height of $A_e$ is bounded by $budget_nu+3e^2 log(2H e)$. This uses positivity of the modified index. For small $e$ in a general model the height of the image is indispensable to this argument.

== Good reduction <sec-line-good>

Call a prime *good for the marked line* if the marks remain distinct in the residue field. This means that each pair of first rows of the frames has determinant a unit at this prime. The frames themselves remain invertible at every prime. Goodness puts no constraint on incidences between the subspaces of the various flags.

At a good $p$ use primes on the symbols $A'_e,h'_e,q'_e,Y'$, and so on, for the construction with the reduced frames and $Z'_v=modp_p Z_v$ in the residue geometry. The coefficient field can be taken to be $Fbar_p$. The radii stay fixed. Reduction of a single flag preserves all its ranks, hence $mu'=mu$. Define
$ Delta_e (p)=h'_e-h_e, quad
  delta_p=sum_(e=1)^(2m) Delta_e (p). $
Set $delta_p=0$ at the other primes.

#lem([Excess sections],key:"extra-sections")[
  At a good prime, $modp_p A_e subset.eq A'_e$ and
  $ 0 <= Delta_e (p) <= I_p (G_e) quad (e>=1). $
  The excess is zero at $e=0$ and at $e>=2m$.
]

#proof[
  The graph of $T_e$ on $A_e$ reduces into the kernel of $overline(G)_e$ on $modp_p S_e=W^e ⊕ L'$. Its first projection is all of $modp_p A_e$, since the graph injection and projection are integral and inverse there. This proves the inclusion.

  The source of the reduced map has the original rank. Its kernel has rank $h'_e$. Hence the increase in kernel rank is the loss in image rank. The image of the reduced map lies in $modp_p J_e$, and the defect is bounded by the full index by #xr("specialization"). The endpoints follow from $A_0=0$ and Riemann–Roch.
]

#thm([The cost of a change of slopes],key:"slope-jump")[
  One has
  $ sum_p delta_p log p <= 2m (budget+10m^2 log(2H m)). $
  For every good $p$, every rational point $P$ and every residue point $P'$,
  $ norm(hat(Y)'_(P'))^2=norm(hat(Y)_P)^2+2 delta_p. $
  The points in this identity need have no relation to each other.
]

#proof[
  Sum the index estimate of #xr("extra-sections") over the primes and use #xr("section-height") with $h(A_e)>=0$. Subtract the two identities of #xr("moment-identity") at ordinary points. The terms involving $m$ and $mu$ cancel. By #xr("every-fiber") the laws extend unchanged to the marked points.
]

In particular the increase at a good prime measures exactly the sum of the extra section ranks in all twists. No cancellation between twists occurs. By #xr("slope-convex") all convex functions of the slope have weakly larger expectation after reduction.

== Control of the subspaces <sec-line-distance>

We record a useful way of turning intersections into a metric estimate.

#lem([Comparing two integral flags of equal mean],key:"flag-loss")[
  Let $X,X'$ have the same mean and integral weights in $[-m,m]$. At the cuts $1-m<=i<=m$ suppose
  $ r(X(i) sect X'(i))>=r(X(i))-c_i. $
  Then
  $ sum_i rho(X(i),X'(i))<=2 sum_i c_i, quad
     d(X,X')^2<=4m sum_i c_i. $
]

#proof[
  The rank distance on a cut is at most $r(X'(i))-r(X(i))+2c_i$. The rank differences sum to zero. By #xr("threshold-rel") the sum of distances is the expectation of $abs(u-v)$ under the pair law. Use $(u-v)^2<=2m abs(u-v)$.
]

#thm([Simultaneous control of all ordinary fibers],key:"ordinary-good")[
  Suppose that $p$ is good and integral coordinates of $P$ reduce to a nonzero pair representing an unmarked point $P'$. Then
  $ d(modp_p Y_P,Y'_(P'))^2 <= 4m delta_p. $
]

#proof[
  The point $P$ is unmarked as well. Evaluate $modp_p A_e$ at $P'$. The image lies in both $modp_p U_e (P)$ and $U'_e (P')$ by specialization and the inclusion of #xr("extra-sections"). The kernel lies in the kernel on $A'_e$, of rank $h'_(e-1)$ by #xr("successive-eval"). Thus the intersection has rank at least
  $ h_e-h'_(e-1)=q_e-Delta_(e-1)(p). $
  Use #xr("flag-loss") at $i=m+1-e$. The two endpoint defects vanish.
]

#ex([Two distinct marks, two coinciding directions])[
  Work in a rational plane with rank one half on a line. At zero and infinity assign weight one to a line and weight zero to its quotient. Take the lines generated by $(1,0)$ and $(1,p)$ in the standard integral plane. Use radius one at both points. All primes are good for these marks. In characteristic zero the two lines split the space, so both slopes are one. At $p$ they coincide and the slopes are two and zero. Exactly the constant numerator space $A_1$ gains rank, by one half. The second moment goes from one to two. Every ordinary fiber of the reduced system now has a distinguished line, while the reduction of the original slope flag is scalar.
]

#source[The section bounds are compared with #raw("M54562.w234850") and #raw("w755707") in project 11. The reduced frames and flags are specified by #raw("M69642.w494126.w540751"). The pair of assertions in #xr("slope-jump") and #xr("ordinary-good") gives #raw("M69642.w908431"), the good reduction field of #raw("w339979"). Compare #raw("M58553.w848080").]

#problems[
#exercise([When no jump occurs])[
  At a good prime prove that the entire ordinary family commutes with reduction at all points covered by #xr("ordinary-good") if the second moments agree at just one pair of points. Which assertion about the maps $G_e$ follows, and which assertion about their full local indices needs the purity criterion?
]

#exercise([Multiplicity at a single prime])[
  In the example replace the second vector by $(1,p^a)$ for $a>=1$. Compute the index of the sum of the two integral lines and the rank defect of its reduction. Explain why the full index can give a strict overestimate of the slope jump.
]
]
