#import "style.typ": *
#let gen=math.op("gen")

= Degree on the completed geometry <ch-relaxation>

#intro[Two systems of sections may give the same family of fibers and still have different degrees. To assign a degree to the family we ask for the least cost of approximating it. We will prove that this prescription keeps the degree of every test subbundle. We must also show that an increasing list of approximations can be chosen when the original subspaces form a chain.]

== The cost of a family <sec-family-cost>

Use either choice of levels in #xr("level-convention"). For a representative $B$ of finite $b$ at some level, write $[B]$ for the resulting family in $cal(M)$. Define
$ overline(b)(U)=sup_(eps>0) inf_(rho_gen ([B],U)<eps) b_0 (B). $
The infimum ranges over all allowed levels and representatives. This function takes values in $[0,infinity]$. It vanishes at the zero and full families. It is lower semicontinuous. Indeed if the infimum in one neighborhood exceeds $c$, the same is true at nearby points using smaller neighborhoods. It is bounded above on each represented family by the cost of any representative.

#prop([Submodularity after completion],key:"relaxed-submodular")[
  For $U,V in cal(M)$,
  $ overline(b)(U ∧ V)+overline(b)(U ∨ V)
      <=overline(b)(U)+overline(b)(V). $
]

#proof[
  Assume the right side finite. Choose sequences of representatives converging to $U,V$ with costs converging to the two infimal values. At each stage pull them to a common level. This leaves the normalized costs unchanged. Apply #xr("degree-loss"), divide by the level and pass to the lower limit. Both lattice operations are continuous.
]

== The old degree is preserved <sec-cost-faithful>

Consider first a test subbundle $B$ at level one. At a fixed index $f>=1$, a form $s$ belongs to $Gamma_f (B)$ precisely when $s(P) in B(P)$ at every $K$-point. Indeed the induced section of the locally free quotient vanishes on a dense set and hence vanishes. The test therefore gives an identity in the ranked lattice,
$ Gamma_f (B)= ⋀_(P in C(K)) ev_P^(-1) B(P). $
To justify the infinite meet, use the representation only for the individual inclusions. The meet is a distinguished subspace, its vectors satisfy each condition, and so it is contained in $Gamma_f (B)$. The converse follows from the inclusions in the other direction. There is no need for the representation to preserve arbitrary intersections.

#lem([Finite tests for a lower bound],key:"finite-degree-test")[
  Given $eps>0$, there exist $f>=1$ and a finite set $T$ of $K$-points such that every system $D$ at any level $q$ satisfies
  $ b(D) slash q >= b(B)-eps-(f+card T) rho_gen ([D],[B]). $
]

#proof[
  Choose $f$ with $b(B)=f r_B-r(Gamma_f (B))$ and then a finite set $T$ for which the intersection of the corresponding conditions has rank at most $r(Gamma_f (B))+eps$. This is possible by continuity of rank on decreasing finite meets.

  Upstairs take forms in index $q f$. At the point over each $P in T$, require the length-$q$ jet to belong to the jets of $pi_q^* B$. By the residue decomposition of #xr("system-pull-rank") the constraint space for all points has rank at most
  $ q(r(Gamma_f (B))+eps). $
  To see the simultaneous assertion, identify the forms with $S_(q-1) otimes pi_q^* S_(f-1)$ in the polynomial coordinates. At each point the condition is that all $q$ components evaluate downstairs in $B(P)$. The basis used for $S_(q-1)$ can change with the point, since the same subspace is prescribed in every component.

  Put $eta=rho_gen ([D],[B])$. Replacing each jet condition by that of $D$ increases the rank of the intersection by at most $q eta$ per point, by #xr("degree-loss") and contraction under inverse images and intersections. The new intersection contains $D_(q f)$. Thus
  $ r(D_(q f)) slash q <= r(Gamma_f (B))+eps+(card T)eta. $
  Subtract from $f r_D$, use $r_D>=r_B-eta$ and apply #xr("system-degree").
]

#thm([Preservation of geometric degree],key:"cost-preserved")[
  For a test subbundle $B$ at level $q_0$,
  $ overline(b)([B])=b(B) slash q_0. $
]

#proof[
  For level one take the infimum in shrinking neighborhoods in #xr("finite-degree-test") and let $eps$ decrease to zero. The representative itself gives the other inequality. For $q_0>1$ pull all approximants to levels divisible by $q_0$. Start the same argument at that level, with relative level $q slash q_0$, and divide by $q_0$.
]

The use of jets in the proof explains why testing only the ordinary evaluations of the approximating systems at the lifted points would be insufficient. Each downstairs condition must count $q$ times upstairs.

== Approximating a filtration <sec-cost-approx>

Use the complete cone $Filt(cal(M))$ of #xr("fil-complete") on the moving lattice. Its metric is denoted by $d_gen$. Evaluation at a point preserves ranks, order and limits of monotone sequences. It therefore gives a square-integrable filtration in the original coefficient geometry. The evaluation is a contraction since intersections can only enlarge. In fact,
$ d_gen (F,G)=sup_P d(F_P,G_P)=lim_P d(F_P,G_P), $
where the limit is cofinite. For finite filtrations this follows from #xr("moving-lattice") by expanding the pairings into intersections. The formula for general filtrations follows by uniform approximation using the contractions.

Define
$ overline(b)(F)=integral_RR overline(b)(F(s)) dif s. $
The integrand is measurable because the chain of cuts is left-continuous for rank distance and the cost is lower semicontinuous. By #xr("single-cut") and Fatou's lemma the integrated cost is lower semicontinuous on the cone.

#lem([Simultaneous approximation],key:"cost-recovery")[
  Every $F in Filt(cal(M))$ can be approximated in $d_gen$ by finite filtrations $F_n$ of actual systems, using a single level in each $F_n$. If $overline(b)(F)$ is finite, they can be chosen with
  $ b_0 (F_n) arrow.r overline(b)(F). $
]

#proof[
  First suppose $F$ has bounded weights on a finite uniform mesh, so the integral of the cost is the mesh times a sum over a decreasing list of cuts. Choose representatives close to each cut with costs near their infima when finite. Pull them to a common level. Sort by successive comparisons, putting the join first and the meet second. For definiteness insert each entry into the preceding sorted list by comparing successively from right to left. This sorts in any lattice. Indeed the value passed to the left is the join of the incoming entry with the entries already passed, and the meet left in each position lies below both the incoming value and the previous occupant. Induction from the right gives a decreasing output.

  The comparisons are continuous in the moving lattice and fix the desired ordered list. Thus the actual sorted systems approach that list after passage to families. Each comparison can only decrease the sum of the costs by #xr("degree-loss"). With a fixed mesh and bounded range, convergence of all cuts gives convergence in $d_gen$ by #xr("threshold-rel") and the bound of a square by the range times the absolute difference. Lower semicontinuity supplies the matching lower bound on the costs.

  For general $F$, take a small mesh $delta$ and divide a large interval $[-R,R]$ into equal cells of length $delta$. Choose a common offset $theta in (0,delta)$ and on each cell use the cut of $F$ at the left endpoint plus $theta$. Use left-open, right-closed cells, with full and zero cuts outside the interval. Under the resulting approximation each weight moves by at most $delta$ after clipping. The error tends to zero by square integrability as $R$ grows and $delta$ decreases. The average over $theta$ of the integrated cost equals
  $ integral_(-R)^R overline(b)(F(s)) dif s. $
  If this is finite, choose an offset with cost at most this average plus an arbitrarily small error. Apply the finite assertion and take a diagonal sequence. Lower semicontinuity again gives the reverse inequality for the lower limit.
]

== The complete functional <sec-complete-functional>

The quantities $L^0_P (F,Z)$ on finite representatives have the mixed Lipschitz estimate #xr("long-real") with the same constant one. Indeed the factor $q$ in the input distance is cancelled by the normalization. They therefore extend uniquely to all $F$ in the complete cone, with
$ abs(L^0_P (F,Z))<=norm(F) norm(Z). $
For a finite list of marked points with square-integrable inputs write
$ Delta_Z (F)=sum_v L^0_(P_v)(F,Z_v)-overline(b)(F), $
with value $-infinity$ if the cost is infinite.

#thm([A closed concave functional],key:"closed-degree")[
  The function $Delta_Z$ is upper semicontinuous, positively homogeneous for positive dilations of $F$ and concave along geodesics. It takes value zero at the zero filtration.
]

#proof[
  The semicontinuity follows from the preceding assertions. The cost scales by substitution in its defining integral. The local terms scale by the same rule on finite filtrations and then by continuity. For concavity take two inputs $F,G$ in the cone with finite cost. Approximate both by #xr("cost-recovery"), at common levels. The normalized version of #xr("delta-concave") holds at each such level. Under passage to families the interpolants converge to the geodesic point by #xr("sum-Lipschitz"). The relaxed cost there is at most the lower limit of the costs of the representative interpolants, and the local terms converge. The resulting inequality is the required concavity.
]

#source[Compare the uniform approximation and degree in project 11, #raw("M57330.w623087"), #raw("w738137") and #raw("w775528.v201174"). The integral of the extended-valued cost is #raw("M82523.w628217.v593690"). The finite jet argument verifies that the passage to the completed metric keeps the ordinary degree of the geometric test objects.]

#problems[
#exercise([A cost hidden by the fibers])[
  Compute the relaxed cost in the example of #xr("sec-generic-lattice"). Explain why the proof of #xr("finite-degree-test") would fail for that particular system of sections.
]

#exercise([Projection to a single point])[
  Show that the fiber of a moving filtration at one $K$-point determines its weight law. Give two distinct moving filtrations with the same value at one point and positive generic distance.
]
]
