#import "style.typ": *
#let sat=math.op("sat")

= Recovering a filtration at a place <ch-spectrum>

#intro[Classically one may describe a norm by its unit ball, or by the nested subspaces obtained by separating the weights of a diagonal expression. We have a lattice for each flag and for every positive multiple of the flag. Moving out along this ray and intersecting with the standard lattice recovers a family of pure subobjects. We shall recover even the ranks of matrix images of these subobjects.]

== The limit of a ray <sec-limit-ray>

Fix an arithmetic rank as in #xr("arith-rank"). Use either $f=J$ with the trivial valuation on $QQ$, or $f=f_p$ at a finite prime. The symbols $A_x$, $Y_s$, $O_t$, $ell$ refer to the corresponding finite degree lattice of #xr("generating-lattices"). For any flag $x$ let $X$ denote a real random variable having the weight law of $F_x$. Only this law will be used in the single-flag formulas.

For $u>0$ and $t in RR$ put
$ B_u (t)=A_(u x) [-u t], quad C_u (t)=B_u (t) sect O. $
The multiplication $u x$ acts on the heights of the flag. The brackets translate in the local lattice. By #xr("forced-sum") the rational weight law of the scaled flag is that of $u X$.

#lem([Nested intersections],key:"nested-rays")[
  For fixed $t$ the lattices $C_u (t)$ decrease with $u$. For fixed $u$ they decrease with $t$. Moreover, for $h>0$,
  $ F_h (C_u (t))=integral_(-h)^0 Prm(X>=t+s slash u) dif s. $
]

#proof[
  Take $0<u<=v$. By #xr("pair-exact") and #xr("pair-J"), applied on the common ray, we have
  $ delta(B_v (t),B_u (t))=(v-u) bb(E)(X-t)_+, quad
    delta(B_u (t),O)=u bb(E)(X-t)_+. $
  Here the two scaled filtrations use the same $X$, since both come from one filtration by dilating its heights. Thus equality holds in the directed triangle inequality from $B_v$ to $O$ through $B_u$.

  In a modular lattice, equality $delta(S,W)=delta(S,T)+delta(T,W)$ implies $S sect W<=T$. Indeed the difference of the right and left sides equals
  $ ell(T)-ell((S sect T)+(T sect W))+
    ell(S sect W)-ell(S sect T sect W), $
  and both differences are nonnegative. This proves the first monotonicity. The second follows from the translation order. Finally modularity and $O_(-h)<=O$ give
  $ F_h (C_u (t))=delta(B_u (t),O_(-h))-delta(B_u (t),O). $
  Use #xr("relative-distribution") for the law $u(X-t)$ and integrate its tail between $-h$ and zero.
]

#thm([The local representative of a cut],key:"local-cut")[
  At each floor the decreasing limit
  $ D_x (t)=lim_(u arrow.r infinity) (A_(u x) [-u t] sect O) $
  exists. It defines a pure profile with
  $ r(D_x (t))=Prm(X>=t). $
  These profiles decrease with $t$ and are left-continuous in the rank metric. For the zero flag the value is $O$ at $t<=0$ and zero at $t>0$.
]

#proof[
  Take the limit in each finite band, using completeness and continuity of reduction. For every $h>0$, #xr("nested-rays") gives
  $ F_h (D_x (t))=h Prm(X>=t) $
  by bounded convergence. The argument approaches $t$ from below for $s<0$, which explains the closed upper tail also at an atom. Apply #xr("purity-criterion"). For two nested pure profiles the rank distance is the difference of the ranks, proving left continuity. The zero flag has point mass at zero.
]

There is no choice of basis or simultaneous diagonalization in this construction. The cuts are taken from the rays themselves. We next check that the construction can be reversed.

== Reassembling a lattice <sec-reassembly>

Joins below are integral joins of profiles, formed at each floor. An infinite family bounded above by a profile has a join. At a fixed floor take the supremum of finite joins in the bounded interval supplied by the upper bound. Reduction commutes with the increasing limit.

#thm([Reconstruction on a ray],key:"spectrum-ray")[
  For every $u>0$ and $beta in RR$,
  $ A_(u x) [u beta]= ⋁_(b in RR) D_x (b-beta)[u b]. $
]

#proof[
  Put $S=A_(u x) [u beta]$. By #xr("local-cut"), $D_x (b-beta)<=S[-u b] sect O$, which gives one inclusion. Fix a floor $a$. Choose any increasing list $a=t_0<t_1<dots<t_l$ and put $P_i=D_x (t_i slash u-beta)$. Add the terms $P_i [t_i]$ successively to $O_a$. At the $i$th stage the previous sum lies in $O_(t_(i-1))$. The increase in length is therefore at least
  $ F_(t_i-t_(i-1)) (P_i)=(t_i-t_(i-1))Prm(u(X+beta)>=t_i). $
  This is the length added even over the larger floor $O_(t_(i-1))$. Refine the partition and send its last point to infinity. The sum of the lower bounds tends to
  $ integral_a^infinity Prm(u(X+beta)>=t) dif t
      =delta(S,O_a) $
  by the pair formula. The upper bound was $S+O_a$, so strictness of length gives equality at the chosen floor. This works for every floor.
]

For an anchored integer presentation $s=(V,x,beta)$ in $m$ rows write $u s=(V,u x,u beta)$. Form the decreasing family of integral profiles
$ R_s (b)=sum_i v_i D_(x_i) (b-beta_i)<=O. $
The sum here is the actual image over the local ring. Saturation will be indicated separately. Commuting the columns and the finite sums with the increasing joins at each floor gives
$ Y_(u s)= ⋁_(b in RR) R_s (b)[u b]. $ <spectral-sum>
Indeed #xr("generating-lattices") gives this equality after adjoining any floor. The formulation uses one common level $b$ because a join over the levels of all the generators may be regrouped at will.

#ex([One scalar column])[
  At a prime $p$, take a column $p^l$ with zero flag and offset $a$, together with an anchor of zero flag and offset zero. On $0<b<=a$ the profile is $O_(-l)$ if $l>=0$. At scale $u$ the degree is $(u a-l)_+$ for $a>=0$. Saturating all the profiles first would instead give $u a$. This example separates two operations that agree on pure terms but can differ on their images.
]

== Measuring a finite interval <sec-window-measure>

For $S$ of finite degree in $m$ coordinates and $a<b$, set
$ B(S;a,b)=m(b-a)+ell(S+O_a)-ell(S+O_b). $
By modularity this is the length of $(S sect O_b)+O_a$ relative to $O_a$. It is additive on adjacent intervals. By #xr("relative-distribution"),
$ B(S;a,b)=integral_a^b sigma_(S O) ([t,infinity)) dif t. $
We will use the two ranks of any integral profile $R<=O$,
$ r_0 (R)=lim_(h arrow.r 0^+) F_h (R) slash h, quad
   r(R)=lim_(h arrow.r infinity) F_h (R) slash h. $
Both exist by #xr("convex-growth"), with $r_0<=r$. Equality characterizes purity. For a matrix image the first number can be smaller even than its rank in the band of width one.

#prop([Two bounds on a band],key:"spectral-band")[
  Write $S=Y_(u s)$ and $R=R_s$. For $a<b$ and $h=b-a$,
  $ F_h (R(b slash u)) <= B(S;a,b)<=h r(R(a slash u)). $
]

#proof[
  The term $R(b slash u)[b]$ is contained in $S sect O_b$, giving the lower bound. Put $P=sat(R(a slash u))$. Take any finite partial sum of the spectral expression for $S$ and add the floor $O_a$. All terms at heights at most $a$ disappear into this floor. The others lie in $P[T]$ for $T$ at least $b$ and at least the greatest height used. By purity $P[T] sect O_b=P[b]$. Thus the partial sum with its floor, intersected with $O_b$, lies in $P[b]+O_a$ by modularity. Pass to the increasing limit using continuity. The last bound has length $h r(P)$ over the floor, as required.
]

#cor([Bounds on the local weight distribution],key:"spectral-distribution")[
  For every $u>0$ and real $b$,
  $ r_0 (R_s (b)) <= sigma_(Y_(u s) O) ([u b,infinity)) <= r(R_s (b)). $
  The three functions of $b$ are left-continuous. Their differences from $m bold(1)_(b<0)$ are absolutely integrable, with a common integrable majorant independent of $u$.
]

#proof[
  In a band of width $h$, changing one summand of $R_s$ changes the length by at most $h$ times the change in rank of the corresponding nested pure cuts. Divide by $h$ and take either limit to obtain left continuity at both ends. Apply #xr("spectral-band") on an interval of width $h$ ending at $u b$, divide by $h$ and let $h$ decrease to zero.

  The upper rank for $b>0$ is bounded by the sum of the upper tails of all the shifted flags. For $b<0$ select one standard column in each row. The lower rank is at least the sum of the tail probabilities of the corresponding flags, since their integral direct sum is pure and contained in $R_s$. Thus the deficit from $m$ is bounded by the sum of the corresponding lower tails. All these tails are integrable by the finite first moments.
]

#source[The comparison of local and rational cut ranks in project 11 leads to the pure representatives of #raw("M12628.w530795"). We shall establish it by varying the scale in the last band inequalities. The relative distribution used here comes from the finite degree lattice, before passing to a generic or a special fiber.]

#problems[
#exercise([A jump])[
  Take $x=0$. Compute the limits in #xr("local-cut") if the moving threshold $t$ is replaced by $t+u^(-1 slash 2)$. Identify the limit at zero.
]

#exercise([Several scalar columns])[
  Give columns $1,p^a,p^b$ the zero flag and offsets $0,x,y$ at the prime $p$. Draw the graph of the local degree against the common scale $u$, and recover its initial and final slopes from the spectral profiles.
]

#exercise([A fractional displacement])[
  Compute the initial rank, rank at width one, and rank at infinite precision of $O_(-a)$ in one coordinate for $0<a<1$. Which of the three numbers can be read from the reduction modulo $p$?
]
]
