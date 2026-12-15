#import "style.typ": *
#let gen=math.op("gen")

= Inserting a new marked point <ch-insertion>

#intro[Suppose the marked problem has been solved and we read the answer at another point. What happens if we impose that answer as a new local condition? Within a range set by the degree of the logarithmic cotangent bundle, the solution changes by a known scalar multiple. No subspaces have to be recomputed. We first prove a precise statement about jets that explains this phenomenon.]

== An identity on the jet space <sec-jet-sum>

For now use the ordinary line with $k>=2$ marks, $d=k-2$, arbitrary inputs $Z_v$ and $H=H(Z)$. At an unmarked point $P$ put $Y=H_P$, $J_n=J_(P,n)$ and use $T_n$ from #xr("sec-long-jet"). Fix $t>=0$ with $t d<=1$.

#lem([Recognizing addition by cuts],key:"sum-by-cuts")[
  For square-integrable filtrations $A,B,C$ on the same object, suppose
  $ A(a) sect B(b) subset.eq C(a+b) quad "for all" a,b, quad
    av(C)=av(A)+av(B). $
  Then $A joinP B=C$.
]

#proof[
  First $A(a) sect B(b)$ is always contained in $(A joinP B)(a+b)$. In the finite case this is the grid formula. In general approximate each list by finite truncations and roundings retaining the indicated threshold as a grid point, so its cut is unchanged. Addition is continuous. At a continuity threshold below $a+b$ the cuts of the sums converge by #xr("single-cut"). Let the threshold tend to $a+b$ from below.

  For any $s$ the join of the intersections with $a+b=s$ thus lies inside both $C(s)$ and $(A joinP B)(s)$. Its rank is at least the mass of $u+v>s$ in the pair law of $A,B$. Indeed the corresponding open half-plane is covered by the rectangles $u>=a,v>=s-a$ with rational $a$, and each finite union has the correct rank by #xr("grid"). The law of the sum is the law of $u+v$ by finite approximation. Hence the rank of $C(s)$ is at least the rank of the sum cut at almost every threshold. The means are the same, so the ranks agree almost everywhere. At these thresholds the common subspace already has the required rank. Left continuity proves equality everywhere.
]

#thm([Addition and order of vanishing],key:"jet-addition")[
  In the rank-$n$ coefficient space,
  $ T_n (0) joinP t J_n H=T_n (t Y). $
]

#proof[
  The case $t=0$ is immediate. Take a jet in the intersection of the cuts at $a$ for $T_n (0)$ and at $b$ for $t J_n H$. Its first $h=max(0,ceil(a))$ coefficients vanish, with nothing to prove if $h>=n$. Divide by the parameter to power $h$. The resulting jet is in $J_(n-h)(H(b slash t))$. By #xr("real-crossing") its coefficient of index $i-h$ for $h<=i<n$ belongs to
  $ Y(b slash t-(i-h)d) subset.eq (t Y)(a+b-i), $
  since $b-t(i-h)d>=b-(i-h)>=a+b-i$. This is precisely the claimed cut inclusion in #xr("sum-by-cuts"). The two means agree. Both equal $n(n-1) slash 2+t n av(Y)$ because taking jets multiplies all the cut ranks by $n$.
]

== A lower bound for the local contribution <sec-local-lower>

#thm([A new local test],key:"new-local-test")[
  For either choice of levels in #xr("level-convention"), every moving test filtration $G$ in the completed cone satisfies
  $ t ⟨G,H⟩_gen <= L^0_P (G,t Y)<=t ⟨G_P,Y⟩. $
  In particular $L^0_P (H,t Y)=t norm(H)^2$.
]

#proof[
  For the upper bound first take an integral local input $X$ and a single saturated system $B$. Filter the jets contributing to $l_P (B,X)$ by their order of vanishing. In position $i$ the leading coefficient belongs to $B(P) sect X(R-i)$ by division. Summing these rank bounds and subtracting $R r_B$ gives
  $ l_P (B,X)<=⟨1_(B(P)),X⟩. $
  Average over rounding parameters and use continuity. Integrating on test filtrations gives the same bound on the ordinary line. Normalization at every level and continuity give the upper bound for the complete problem.

  For the lower bound on the ordinary line, pairing a sum $A joinP B$ with a fixed filtration gives at least the sum of the separate pairings. This follows from the concavity in #xr("cat0") and homogeneity. Pair #xr("jet-addition") with $J_n G$. By #xr("jet-contraction") and continuity,
  $ &⟨J_n G,T_n (t Y)⟩-⟨J_n G,T_n (0)⟩ \
   &quad >= t ⟨J_n G,J_n H⟩ >= n t ⟨G,H⟩_gen. $
  Divide by $n$ and use #xr("long-real"). That limit holds also for completed $G$ since the normalized expressions have a common Lipschitz bound in $G$ by the four-point inequality.

  For the perfect line begin with inputs in $q^(-1) ZZ$ with finitely many weights and a test from some finite level. Pass to a common level $q'$ divisible by $q$. The solution there with integral orders $q' Z_v$ is the representative of $H$ with the weights multiplied by $q'$, by #xr("recover-bundle"). Apply the ordinary inequality upstairs and divide by $q'$. Density of the tests and #xr("perfect-density") prove the general case. Finally at $G=H$ the two bounds coincide.
]

#cor([Stability under local error],key:"local-error")[
  Put $mu=av(H)$ and $sigma=norm(H^circ)$. For any local $X$,
  $ L^0_P (H,X)-mu av(X)
       >=t sigma^2-sigma d(X^circ,t Y^circ). $
]

#proof[
  Translating the test by $a$ adds $a av(X)$ to the local term by its integral definition. Translating the local input by $b$ adds $b av(H)$ by the long-jet formula. These laws persist after normalization and completion. Consequently the left side is $L^0_P (H^circ,X^circ)$. At $X=t Y$ it equals $t sigma^2$ by #xr("new-local-test"). Apply the mixed Lipschitz estimate with zero as the second test.
]

== Exact insertion <sec-insertion>

#thm([Inserting several points],key:"insert-marks")[
  Choose distinct new points $Q_i$ outside the original marks and take $t_i>=0$ with $(k-2)t_i<=1$ for each $i$. With either set of levels, add at $Q_i$ the local condition $t_i H_(Q_i)$. Then the new solution is exactly
  $ H'=(1+sum_i t_i) H. $
  If instead the added conditions are $X_i$, the distance of the resulting solution from this formula is at most $sum_i d(X_i,t_i H_(Q_i))$, both generically and at every point.
]

#proof[
  Write $c=1+sum_i t_i$. For the exact inputs let $Delta'$ denote the new degree. For every test $G$,
  $ Delta'(G)&=Delta_Z (G)+sum_i L^0_(Q_i)(G,t_i H_(Q_i)) \
      &<= c norm(G) norm(H). $
  Use #xr("real-solution") and #xr("sec-complete-functional") for the inequality. At $G=H$ equality follows from #xr("new-local-test"). Subtract $norm(G)^2 slash 2$ and maximize the scalar quadratic. Its maximum is attained by $c H$ by homogeneity. Uniqueness proves the assertion. The last statement is #xr("real-stability") at the enlarged set of points.
]

The number of inserted points does not enter the restriction on each $t_i$. The proof tests them simultaneously against the original solution. For three marks the whole filtration at a fourth point may be used once, giving twice the original solution.

== An endpoint calculation <sec-insert-sharp>

#ex([Three lines revisited])[
  Take the integral three-line problem of #xr("moving-KS"), with slope filtration $H$ of weights two and one and moving line $B$. At a new point $P$ put $M=B(P)$. For a positive integer $a$,
  $ l_P (B,a 1_M)=1 slash 2. $
  In fact use radius $a$. The first $a$ coefficients of a jet of length $2a$ must lie in $M$. A local generator of the moving line has projection to the quotient by $M$ vanishing to order exactly one, since the map is a projectivity. Its scalar multiplier must therefore vanish to order at least $a-1$. This leaves $a+1$ independent scalar coefficients, of total rank $(a+1) slash 2$. Subtraction of $a slash 2$ gives the stated value.

  By rounding, $l_P (B,t 1_M)=min(t,1) slash 2$ for $t>=0$. Here the representative and the input are from level one, and the calculation persists on the perfect line. We have $H_P=1+1_M$ and $H=1+1_B$ in the sense of their two-step weights. Translating and adding the two contributions gives
  $ L^0_P (H,t H_P)=2t+1/2 min(t,1). $
  The target value $t norm(H)^2$ is $5t slash 2$. For $t>1$ it is strictly larger. Thus $(1+t)H$ fails the norm equality for the enlarged problem in #xr("real-solution"). The insertion range is sharp for three points.
]

#source[In project 11 compare #raw("M36741.w196742"), #raw("w945502"), #raw("w177853") and #raw("w798403"), and the forms in #raw("M99299"). The source uses $xi=1 slash t$ and the threshold $xi>=k-2$ for $t>0$. Here the lower bound and the variational principle together give the insertion theorem.]

#problems[
#exercise([Centered insertion])[
  Replace each inserted input by $t_i H_(Q_i)^circ$. Determine the new solution, including its mean.
]

#exercise([Adding after adding])[
  Compare simultaneous insertion of two new points with successive application of #xr("insert-marks"). Starting with three marks and $t_1=t_2=1$, determine the coefficient to use in the second step. With $t_1=1 slash 3$, does the hypothesis for the second step still hold?
]
]
