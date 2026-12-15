#import "style.typ": *
#let VO=$V otimes_K cal(O)_C$

= A variational principle for the slope filtration <ch-variational>

#intro[The slope filtration maximizes a functional with three terms. The first rewards agreement with the conditions prescribed at the marks. The second charges for the motion of a subspace across the projective line. The third is the quadratic energy of the test filtration. We prove the formula and show that every error in the value controls the distance to the maximizer at every point.]

== Specialization of two moving subspaces <sec-moving-meet>

All subbundles in this chapter are test subbundles as in #xr("test-subbundle"). Write $B(P)$ for $B|_P$ inside $W$. For two such subbundles define
$ r_min = inf_(P in C(K)) r(B(P) sect B'(P)). $
The infimum is convenient since the ranks are real. We do not need it to be attained.

#lem([Total excess of intersection],key:"moving-excess")[
  For every finite set $T$ of $K$-points,
  $ sum_(P in T) (r(B(P) sect B'(P))-r_min)<=b(B)+b(B'). $
  In particular the intersection rank tends to $r_min$ along the cofinite filter on $C(K)$.
]

#proof[
  Take $f$ large enough that both formulas for the ranks of sections have stabilized, and $f>=card T$. Enlarge $T$ to have $f$ points. The intersection $Gamma_f (B) sect Gamma_f (B')$ has rank at most $f r_min$. Indeed, evaluate both at any one point $P$. The image of the intersection has rank at most $r(B(P) sect B'(P))$ and the kernel is the intersection in the preceding index multiplied by $ell_P$. Iterate $f$ times and take the infimum. Thus
  $ r(Gamma_f (B)+Gamma_f (B'))>=f(r_B+r_(B')-r_min)-b(B)-b(B'). $
  Evaluation of forms of degree $f-1$ at $f$ distinct points is injective. At each point the image lies in $B(P)+B'(P)$. Bound the same rank by the sum of these fiber ranks and use modularity. Removing the extra points only decreases the excess. Finiteness of the sum outside each prescribed error follows.
]

The cofinite limit has the role of generic intersection rank. This argument identifies it through actual rational fibers over an infinite field and does not require a choice of rank over $K(C)$.

== The local contribution of a jet <sec-jet-reward>

At a mark $P_v$ use $J_v (B)=J_(P_v,2R_v)(B)$ in the parameter $t_v$ and the allowed coefficient space $L_v$ from #xr("sec-p1-matrix"). Define
$ l_v (B)=r(J_v (B) sect L_v)-R_v r_B, quad
  Delta_E (B)=sum_v l_v (B)-b(B). $
The use of $R_v$ in this notation is harmless. Increasing it by one inserts a zero condition at the start of the jet and a free coefficient at the end. Requiring the first coefficient to vanish amounts to factoring out $t_v$ in the subbundle, since its quotient is locally free. The last free coefficient adds rank $r_B$, which cancels the change in the subtracted term.

#prop([Degree of a generic subspace],key:"moving-degree")[
  Let $A_f (B)=A_f sect Gamma_f (B)$. For all sufficiently large $f$,
  $ r(A_f (B))=(f-m) r_B+Delta_E (B). $
  In particular $Delta_E (0)=0$ and $Delta_E (VO)=mu$, where $VO$ denotes the full trivial bundle.
]

#proof[
  Choose $d$ as in #xr("test-subbundle") and take $f>=d+2m$. The map to the sum of the $J_v (B)$ from $Gamma_f (B)$ is onto. Write each target jet using the generators from $Gamma_d (B)$ with scalar jet coefficients. There are finitely many germs in these expressions. For each generator interpolate its scalar coefficients simultaneously at all marks by a form of degree $f-d$, using #xr("ranked-rr") for the scalar jet map. Frames in a product multiply, so the resulting section realizes the prescribed jets.

  The image has rank $2m r_B$ by #xr("fiber-jet-rank"). The allowed part has rank $sum_v (l_v (B)+R_v r_B)$. Subtract the codimension of this part from $f r_B-b(B)$. This gives the assertion. The two special values follow also from the definitions.
]

#ex([Constant subspaces])[
  For $B=U otimes cal(O)_C$ with $U$ distinguished, $b(B)=0$. Its jets are independent copies of $U$ in the coefficient positions. Summing the ranks $r(U sect Z_v (R_v-j))$ and subtracting $R_v r(U)$ gives
  $ l_v (B)=⟨1_U,Z_v⟩. $
  Thus the local jet formula extends the pairing with a fixed subspace.
]

== The supporting inequality <sec-supporting>

#thm([Comparison at every point],key:"slope-support")[
  For every test subbundle $B$ and every $P in C(K)$ one has
  $ Delta_E (B)<=⟨1_(B(P)),hat(Y)_P⟩. $
  Equality holds for each of the saturated slope subbundles $B_j$.
]

#proof[
  First take $P$ unmarked. By #xr("successive-eval") the kernel on evaluating $A_i (B)$ is $ell_P A_(i-1)(B)$, since division also preserves the generic subspace of $B$. Its image is contained in $B(P) sect U_i (P)$. For large $f$ this gives
  $ (f-m)r_B+Delta_E (B)<=sum_(i=1)^f r(B(P) sect U_i (P))
     =(f-m)r_B+⟨1_(B(P)),Y_P⟩. $
  For the last equality each weight $s$ of $Y_P$ is counted $f-m+s$ times, with its mass on $B(P)$ given by the relative position law.

  If $B=B_j$, the image is precisely $U_(min(i,j))(P)$ by #xr("canonical-HN") and #xr("sat-sheaf"). The intersection on the right is this same space. This proves equality, and its right hand side for $B_j$ has the same value at the marks since the subspaces are nested with fixed ranks by #xr("every-fiber").

  For general $B$, at any $P$ the pairing is
  $ -m r_B+sum_(i=1)^(2m) r(B(P) sect B_i (P)). $
  By #xr("moving-excess") it is at least its cofinite limit. The unmarked points are cofinite, so the bound holds everywhere.
]

#cor([A formula for each slope cut],key:"slope-degree")[
  For $1<=j<=2m+1$,
  $ Delta_E (B_j)=sum_(i=1)^j p_i lambda_i=h_j+(m-j) q_j. $
  In particular this is the sum of the largest $q_j$ units of slope mass.
]

#proof[
  The pairing in #xr("slope-support") on $B_j$ is the integral of the weight on the part of the law with index at most $j$. Now use $h_j=sum_(i<=j) (j+1-i) p_i$.
]

== The maximum and its uniqueness <sec-variational>

Let $F$ be a finite decreasing filtration by test subbundles, left-continuous, full at the bottom and zero at the top. Its evaluation $F_P$ is a filtration in $W$. Its weight law, hence its norm $norm(F)$, is independent of $P$. Put
$ b(F)&=integral_RR b(F(s)) dif s, \
  L_v (F)&=integral_RR (l_v (F(s))-1_(s<0) mu_v) dif s, \
  Delta_E (F)&=sum_v L_v (F)-b(F). $
These are finite sums, since the integrands vanish for sufficiently large $abs(s)$. In the first line we use $b(VO)=0$. For the second we use $l_v (VO)=mu_v$. Let $H_E$ denote the filtration with cuts $B_(e(s))$, equal to the full bundle at indices above $2m+1$. Thus $(H_E)_P=hat(Y)_P$.

#thm([The variational principle],key:"bundle-maximum")[
  The functional $Delta_E (F)-norm(F)^2 slash 2$ has maximum $norm(H_E)^2 slash 2$ attained uniquely by $H_E$. More precisely, at every $K$-point $P$,
  $ frac(norm(H_E)^2,2) - (Delta_E (F)-frac(norm(F)^2,2))
      >=frac(d(F_P,hat(Y)_P)^2,2). $
]

#proof[
  Integrate #xr("slope-support") after subtracting $1_(s<0)mu$ on both sides. On the right, the identity
  $ integral_RR (1_(x>=s)-1_(s<0)) dif s=x $
  applied in the pair law gives $⟨F_P,hat(Y)_P⟩$, since $av(hat(Y)_P)=mu$. The result is $Delta_E (F)<=⟨F_P,hat(Y)_P⟩$, with equality for $H_E$. Complete the square using the metric formula of #xr("sec-grid").

  Equality at the maximum forces equality of the filtrations on all $K$-fibers. Two subbundles with locally free quotients which agree on these fibers agree as sheaves. Indeed the composite of either inclusion with the quotient by the other vanishes on all these fibers. In local frames each matrix entry is a regular function vanishing on a dense set since $K$ is infinite. Apply this argument to each cut.
]

#cor([The constant test],key:"sum-support")[
  For every square-integrable filtration $X$ at a single fiber and every $P$,
  $ sum_v ⟨X,Z_v⟩<=⟨X,hat(Y)_P⟩. $
]

#proof[
  For finite $X$ take the test with constant cuts and use the calculation above. Pass to general $X$ by continuity of the pairings in #xr("pair-limit").
]

#source[In project 11 the expressions $l_v$ and $L_v$ occur as #raw("M96835.w625229"). The functions $Delta_E$ are #raw("M91655.w850399") and #raw("w943908"). Compare #raw("M07097.w973928"), #raw("w242273") and #raw("w264937") for the supporting inequalities and equality. The section count here also gives the quantitative estimate at every point.]

#problems[
#exercise([When can a constant test suffice?])[
  Suppose a constant filtration attains the maximum in #xr("bundle-maximum"). Show that every saturated slope subbundle is constant. Prove the converse.
]

#exercise([Excess in the pairing])[
  For test filtrations $F,G$, prove that their fiber pairing is at least its cofinite limit. Bound the sum of the excesses over any finite set of points by $b(F)$ times the oscillation of $G$, plus the same expression with the two interchanged.
]
]
