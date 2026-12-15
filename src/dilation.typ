#import "style.typ": *
#let sat=math.op("sat")

= Two limits of the local degree <ch-dilation>

#intro[Scale all flags and offsets by the same positive real number. Far out on the ray one sees generic rank. At the origin one sees the initial rate at which the images grow in a thin band. The comparison of these limits tells us which operations on the rational subspaces survive at a finite prime.]

== The two slopes <sec-two-slopes>

For a decreasing family of profiles $R(t)<=O$ in $m$ coordinates let
$ I_q (R)=integral_RR (q(R(t))-m bold(1)_(t<0)) dif t $
when the integral is absolutely convergent. The functions $q$ we use are $r_0$ and $r$ of #xr("sec-window-measure"). For an anchored presentation $s$ use $R=R_s$ of #xr("sec-reassembly") throughout. Both integrals exist by #xr("spectral-distribution").

#thm([Dilation of a matrix image],key:"degree-slopes")[
  In the geometry of either $f=J$ or $f=f_p$ one has
  $ I_(r_0) (R) <= frac(f(u s),u) <= I_r (R) quad (u>0), $
  $ lim_(u arrow.r 0^+) frac(f(u s),u)=I_(r_0) (R), quad
    lim_(u arrow.r infinity) frac(f(u s),u)=I_r (R). $
]

#proof[
  Write $S=Y_(u s)$ and $q_u (t)=sigma_(S O) ([u t,infinity))$. The first moment of this distribution, divided by $u$, is
  $ frac(ell(S),u)=integral_RR (q_u (t)-m bold(1)_(t<0)) dif t. $
  The inequalities follow from #xr("spectral-distribution").

  *Large scale.* On a finite interval $[a,b]$, apply #xr("spectral-band") to $[u a,u b]$. The integral of $q_u$ on this interval of parameters is at least $F_(u(b-a)) (R(b)) slash u$. Its lower limit is therefore at least $(b-a)r(R(b))$. Sum on a finite partition and refine to recover the integral of the decreasing function $r(R(t))$. The upper bound is already known. The common integrable tail bounds of #xr("spectral-distribution") extend convergence to the entire degree.

  *Small scale.* Fix $a<b$ and $h>0$. Take $u$ small enough that $u(b-a)<h$. We claim that
  $ frac(ell(S+O_(u a)),u) <= m a+
      integral_a^b frac(F_h (R(t)),h-u(b-a)) dif t+
      integral_b^infinity r(R(t)) dif t. $

  Compute finite joins in the spectral expression of #xr("sec-reassembly") over the floor $O_(u a)$. We may insert $b$ among the levels, and list them in increasing order $a=t_0<t_1<dots<t_l$. When adjoining $R_i [u t_i]$ with $R_i=R(t_i)$, the previous sum already contains $R_i [u t_(i-1)]$ by nesting, also for $i=1$ by the floor. The degree increment is at most
  $ F_(u(t_i-a)) (R_i)-F_(u(t_(i-1)-a)) (R_i). $
  For $t_i<=b$ convexity bounds the secant slope here by
  $ frac(F_h (R_i),h-u(b-a)). $
  Indeed compare with the secant from $u(t_i-a)$ to $h$. Beyond $b$ the slope is at most $r(R_i)$. After division by $u$, the resulting upper estimates are right-endpoint sums of decreasing functions and hence bounded by the claimed integrals. Take the increasing limit over finite joins.

  The claim also bounds $ell(S) slash u$ from above. First let $u$ tend to zero, then let $h$ tend to zero, using bounded convergence on $[a,b]$. We obtain an upper bound on the upper limit equal to
  $ m a+integral_a^b r_0 (R(t)) dif t + integral_b^infinity r(R(t)) dif t. $
  Send $b$ to infinity and $a$ to minus infinity. The tail bounds prove the assertion.
]

#cor([Homogeneity and purity],key:"degree-pure")[
  The function $u |-> f(u s)$ is homogeneous of degree one if and only if every profile $R_s (t)$ is pure.
]

#proof[
  For a homogeneous function the two limits agree. The integrand $r(R(t))-r_0 (R(t))$ is nonnegative and left-continuous, so its zero integral makes it zero everywhere. Apply #xr("purity-criterion"). Conversely if the images are pure the two bounds coincide for every $u$.
]

== Convexity along rays <sec-local-convexity>

#prop([Growth of the loss],key:"degree-convex")[
  The degree $f(u s)$ is convex in $u>0$. In fact if each input $x_i$ is scaled by an individual $u_i>0$, the degree is jointly convex in these parameters and the offsets. On a common ray the local loss
  $ L_p (u)=u J(s)-f_p (u s) $
  is nonnegative, concave, nondecreasing and bounded above by $L_V (0) slash log p$.
]

#proof[
  First all the lattices $S$ of these presentations belong to $cal(X)_m$. For a common scaling, #xr("spectral-distribution") bounds their upper and lower tails by finite sums of square-integrable flag tails. Taking $u=1$ there permits any list of scaled inputs and offsets.

  Let $S,T$ be the two output lattices for the same columns with data $(u_i,beta_i)$ and $(v_i,gamma_i)$. Write $C_lambda$ for their local geodesic of #xr("local-CAT") at $0<=lambda<=1$. For each real $z$,
  $ S[-lambda z] sect T[(1-lambda)z] <= C_lambda. $
  This holds for bounded endpoints by the geodesic formula. For arbitrary endpoints approximate by bounded clippings. The geodesics converge in $d_L$ and hence in the length metric. The fixed shifted intersections also converge in the length metric, proving the inclusion by closedness.

  For each $i$ and real $t$ take $P=v_i' D_(x_i) (t)$, writing $v_i'$ for the fixed $i$th matrix column. Put $a=u_i t+beta_i$ and $b=v_i t+gamma_i$. By #xr("spectrum-ray") the translates $P[a],P[b]$ lie in $S,T$ respectively. Use $z=a-b$. We obtain
  $ P[(1-lambda)a+lambda b]<=C_lambda. $
  Here inclusions of profiles in an intersection are legitimate by #xr("L-into-C"). Taking the join of these terms gives the presentation at the interpolated parameters. Its degree is bounded above by $ell(C_lambda)=(1-lambda)ell(S)+lambda ell(T)$.

  On a common ray $J(u s)=u J(s)$ by #xr("J-context"). The bound follows from #xr("arith-rank") and the choice of zero input radii in logarithmic coordinates in #xr("capacity"). A nonnegative concave function on the positive half-line is nondecreasing, since a negative secant slope would force negative values farther out.
]

There is more information than just the asymptotic ratio. Each prime contributes a limiting loss, and by monotone convergence we have
$ sum_p log p lim_(u arrow.r infinity) L_p (u)<=C(s). $
In fact $C(u s)=C(s)$ by substitution in #xr("capacity"). This estimate will let us pass to successive indices in a flag.

== Recovering the rational subspaces <sec-recover-ranks>

Write $U(x,t)$ for the original cut in the rational rank lattice of #xr("ch-rank"). Its local counterpart is $D_x (t)$. The equality of their ranks was built into #xr("local-cut"). Nothing in the definition of those local cuts directly prescribed the ranks of sums involving different flags.

#thm([The generic ranks of all images],key:"generic-ranks")[
  For any integer matrix $M$ with columns $M_i$, any flags $x_i$ and thresholds $a_i$, we have
  $ r(sum_i M_i D_(x_i) (a_i))=
     r_QQ (sum_i M_i U(x_i,a_i)). $
  On the left one uses the infinite-precision rank of the integral sum. On the right one uses rational rank on the given experiment.
]

#proof[
  If $s$ is anchored, #xr("degree-slopes") gives $I_r (R_s)=J(s)$, since #xr("degree-convex") bounds the loss independently of the dilation. This also holds for the trivial valuation. Adjoin the standard columns to $M$ with zero flag and common offset $v$, and give the original columns offsets $-a_i$. The left integral becomes
  $ m v+integral_v^infinity r(sum_i M_i D_(x_i) (t+a_i)) dif t. $
  Indeed the standard columns contribute the entire lattice for $t<=v$ and zero thereafter. The right side $J$ is the identical expression with $U$ and rational rank. Taking the left derivative at $v=0$ proves the theorem by left continuity, as in #xr("J-recovers").
]

#thm([A comparison functor],key:"comparison-cuts")[
  For each place and each experiment there is a unique rank-preserving map $P$ from the completed rational lattices generated by the cuts into the pure profiles, taking $U(x,t)$ to $D_x (t)$ and preserving the linear operations of the generic fiber. In particular
  $ P(S ⊕ T)&=P(S) ⊕ P(T), \
    P(S sect H^(-1) T)&=P(S) sect H^(-1)P(T), \
    P(H S)&=sat(H P(S)) $
  for every integral matrix $H$. These identifications commute with refinements and relabelings of the experiment.
]

#proof[
  Interpret a rational linear question using the pure representatives for its predicates and the generic operations of #xr("pure-field"), restricting scalars to $QQ$. The top and bottom cuts are correct by #xr("local-cut"). By #xr("eliminate") its rank is determined by the ranks of two images of boxes. These are correct by #xr("generic-ranks"), since saturation does not change the limiting rank. Apply the same argument to intersections. All directed differences and hence all distances are preserved. The map descends through the zero-distance relation and extends uniquely by #xr("defect-distance"). The displayed formulas follow from #xr("generic-image").

  A refinement transports every full formula by transporting its finitely many labels. It preserves the degree of each such formula by the refinement law and the difference-of-degrees definition in #xr("full-formula"). It therefore preserves the completions and their bounded monotone limits. It commutes with the ray construction, which proves naturality first on the cuts and then by density. Relabelings are invertible refinements.
]

#source[The five assertions defining #raw("M12628.w530795") in project 11 are order, purity with rank, direct sums, integral pullbacks and an image inclusion. The reconstruction from image ranks is #raw("w195259") there, and saturation of a sum is #raw("w368118"). These are the comparison data used in #raw("M32461.v746865").]

== Exact reduction for two flags <sec-exact-reduction>

#cor([No deficiency for a pair],key:"pair-reduction")[
  For two labels $x,y$ and arbitrary real $a,b$ the integral sum $D_x (a)+D_y (b)$ is pure at every prime. The two cuts reduce with exactly their rational intersection rank. Consequently the entire relative position law of two generating filtrations is preserved in the residue geometry.
]

#proof[
  Take the two columns equal to one with offsets $-a,-b$. By #xr("pair-exact") the local degree equals the rational degree at all dilations. Apply #xr("degree-pure") at $t=0$. Then #xr("specialization") preserves the join and intersection, and #xr("comparison-cuts") identifies the generic ranks. The rank of each intersection is precisely the value of the joint upper tail at the pair of thresholds.
]

At the trivial valuation the same argument applies to *all* matrix images of the generating cuts by homogeneity of $J$, inserting auxiliary standard columns at strictly negative offsets when necessary. At a finite prime already two lines spanned by integral columns can have a positive deficiency, as in #xr("lines-index"). The pair statement concerns the distinguished unary cuts with coefficient one.

#problems[
#exercise([A first derivative])[
  Express $r_0 (R)$ as the negative of a one-sided derivative of a directed length with a moving floor, for $R$ of finite degree contained in $O$. Compute it on a diagonal matrix of integral elementary divisors.
]

#exercise([Concavity])[
  Show that the ratio $L_p (u) slash u$ is nonincreasing. Find its two endpoint limits. Give an example where the ratio decreases strictly for all sufficiently large $u$.
]

#exercise([Three lines])[
  At a prime take three columns $(1,0),(1,p),(0,1)$ in two rows with zero flags and distinct offsets. Compute the two limiting slopes. Identify the levels on which the integral sum fails to be pure.
]
]
