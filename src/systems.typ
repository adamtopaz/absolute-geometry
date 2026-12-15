#import "style.typ": *
#let sat=math.op("sat")
#let gen=math.op("gen")

= Linear geometry over the function field <ch-systems>

#intro[We have been using vector bundles to produce families of subspaces. We now construct a rank geometry in which the families themselves are subspaces, with scalars in the rational function field. It will remember values at all rational points. Sums and intersections agree with the fiberwise operations generically, and a degree measures how far they can disagree at the remaining points.]

== Systems of sections <sec-section-system>

The construction works in all arities. For an ambient $W^a$ write $W^a[e]$ for the space of $a$-tuples of forms of degree $e-1$ with coefficients in $W$. This is $W^(a e)$, zero for $e=0$. We continue to use an infinite ground field $K$.

#defn([A saturated system],key:"sat-system")[
  A system consists of distinguished subspaces $B_e subset.eq W^a[e]$ for $e>=0$, stable under multiplication by linear forms from index $e$ to $e+1$. It is saturated at the rational points if for every nonzero linear form $l$,
  $ l^(-1) B_(e+1)=B_e. $
  For a saturated system write
  $ B(P)=⋁_(e>=1) ev_P B_e, quad
    J_(P,n)(B)=⋁_(e>=1) J_(P,n) B_e, $
  where the last map takes the first $n$ coefficients in a frame at $P$.
]

Use powers of a linear form nonvanishing at $P$ for the local frames in all degrees. Both suprema are of increasing sequences. They are suprema in the complete ranked lattice. Test subbundles give these systems by $B_e=Gamma_e (B)$. Over a field with nonrational closed points the saturation condition here tests only the linear factors.

#lem([Rank and degree],key:"system-degree")[
  The increments $s_e=r(B_e)-r(B_(e-1))$ increase to a number $r_B<=a$. Every fiber has rank $r_B$ and $r(J_(P,n)(B))=n r_B$. We have
  $ b(B)=sup_(e>=0)(e r_B-r(B_e))=sum_(e>=1)(r_B-s_e). $
  For test subbundles this agrees with #xr("sec-moving-degree").
]

#proof[
  The kernel of evaluation is $ell_P B_(e-1)$ by saturation, so $s_e$ is the rank of the image. These images increase. The kernel for $n$ jets when $e>=n$ is $ell_P^n B_(e-n)$ by successive division. The rank of the image therefore tends to $n r_B$. Telescoping proves the last assertion.
]

Henceforth use systems with $b(B)<infinity$. At finitely many distinct points $P$ prescribe lengths $n_P$. The images of $B_e$ on all these jets together are contained in $⨁_P J_(P,n_P)(B)$. Their ranks tend to the full rank of this sum. Indeed, for any fixed index $d$ one can realize independently all the individual images of $B_d$ in sufficiently large index. Multiply by forms giving one in the chosen local frame at the desired jet and zero at all the others. Such forms exist by #xr("ranked-rr"). Let $d$ increase. We call this the simultaneous jet property.

== Saturation of a sum <sec-sat-sum>

For an arbitrary system $A$, define
$ sat(A)_e=⋁_h h^(-1) A_(e+cdeg h), $
where $h$ runs over products of nonzero linear forms, including the empty product. This is a directed supremum, since two products divide a third. Inverse images under scalar matrices preserve directed suprema by rank continuity. Thus the formula gives a saturated system, the smallest one containing $A$.

Write $M=B ∧ B'$ for the termwise intersections, and $N=B ∨ B'$ for the saturation of the termwise sums. The former is already saturated. Put
$ r_-=inf_P r(B(P) sect B'(P)), quad
   r_+=sup_P r(B(P)+B'(P)). $

#thm([Degree lost on taking the sum],key:"degree-loss")[
  One has $r_M=r_-$ and $r_N=r_+$. Both systems have finite $b$, and
  $ L=b(B)+b(B')-b(M)-b(N)>=0. $
  For distinct points $P$ with arbitrary finite jet lengths $n_P$ one has
  $ sum_P (r(J_(P,n_P)(B) sect J_(P,n_P)(B'))-n_P r_M)<=L. $
  Every summand on the left is nonnegative.
]

#proof[
  Evaluation of $M$ gives $r_M<=r_-$. At index $e$, evaluation at $e$ distinct points bounds $r(B_e+B'_e)$ by $e r_+$. By modularity and $r_-+r_+=r_B+r_(B')$, this gives
  $ r(M_e)>=e r_- -b(B)-b(B'). $
  Divide by $e$ and pass to the limit, using #xr("system-degree"). For $N_e$, each term in the directed supremum is bounded in rank by $e r_+$ by choosing $e$ points avoiding the zeros of its multiplier $h$. The bound persists at the supremum. The fibers of $N$ contain both original fibers. This proves the other equality of ranks.

  Now
  $ r(N_e)-r(B_e+B'_e)=r(N_e)+r(M_e)-r(B_e)-r(B'_e)>=0. $
  Replace the four ranks by their linear terms minus their defects at index $e$. The linear terms cancel. Thus the sum of the defects for $M,N$ is bounded by $b(B)+b(B')$, proving finiteness. The left side tends to $L$.

  Project the inclusion $B_e+B'_e subset.eq N_e$ to the prescribed jets. The rank difference can only decrease. The larger image tends in rank to the total jet rank of $N$. The smaller one is contained in the direct sum of the local jet sums. At a single point the resulting difference in the limit is at least
  $ n_P r_N-r(J_(P,n_P)(B)+J_(P,n_P)(B'))
     =r(J_(P,n_P)(B) sect J_(P,n_P)(B'))-n_P r_M. $
  This is nonnegative since the intersection contains the jets of $M$. Add over the marks and use the simultaneous jet property.
]

At length one the estimate gives #xr("moving-excess") with a smaller right side. It gives more as well. The generic operations $M,N$ are realized on fibers by ordinary intersection and sum up to a rank error tending to zero along the cofinite filter. Indeed the rank differences are exactly the two expressions for the same nonnegative summand.

== A complete lattice of families <sec-generic-lattice>

Put
$ rho_gen (B,B')=r_B+r_(B')-2r_(B ∧ B'). $
By #xr("degree-loss") this is both the supremum and the cofinite limit of the rank distances of their fibers. Systems at distance zero define the same family at every point. Their individual values of $b$ may differ.

#ex([A divisor invisible to rational fibers])[
  Over $QQ$, consider the system of all forms divisible by $X^2+Y^2$. Division by any rational linear form preserves this condition. Its fibers are full at every rational point, yet $b=2$ in arity one. The constant full system has $b=0$.
]

#thm([The moving lattice],key:"moving-lattice")[
  Identify systems at distance zero and complete for $rho_gen$. The result $cal(M)_a$ is a complete modular lattice with strict rank, isometric to the uniform closure of the corresponding families on $C(K)$. Its order is pointwise inclusion. Evaluation at every point preserves rank and order.
]

#proof[
  On systems, sums and intersections are computed up to vanishing rank distance on the cofinite filter by #xr("degree-loss"). Consequently all finite lattice identities and contractions which hold on fibers hold in the quotient. For example, to test the modular identity use the unconditional identity with its smaller argument replaced by its meet with the larger one. The ranks are modular by the two rank formulas. Direct sums are termwise.

  The equality of the two metrics identifies the completion with the indicated uniform closure. The finite operations extend by the contraction estimates of #xr("rank-calculus"). The argument of #xr("lattice-complete") gives arbitrary suprema and infima and strictness of rank on nested elements. In detail, finite joins have bounded ranks, so a sequence of increasing finite joins approaching the supremum of those ranks is Cauchy. Its limit dominates each argument by adjoining that argument to the sequence. The dual argument gives meets.

  Evaluation is order preserving by the inclusion for the meet on each fiber and continuity. Conversely, pointwise inclusion implies zero generic directed distance, since the latter is the supremum of the directed distances. This formula follows by adding the constant rank difference to the symmetric distance and dividing by two.
]

#rem([Specialization])[
  Evaluation can enlarge intersections. For example two moving lines can coincide at a single point. The meet in the moving lattice has fiber zero there if the lines are generically distinct. The distinction between a rank-preserving order map and a map preserving all finite linear operations is essential.
]

== Rational functions as scalars <sec-rational-functions>

Represent a matrix over $K(t)$ by a homogeneous polynomial matrix $G$ of degree $d$ after clearing denominators and homogenizing, with $t=X slash Y$. Multiplication of the whole matrix by a nonzero rational function makes no difference to its images or kernels on subspaces. To act on graphs one clears denominators in the whole system of equations.

#prop([Polynomial matrices],key:"polynomial-matrices")[
  On a system $B$ form the coefficient kernel $K_e=kerop G sect B_e$ and let $D$ be the saturation of the image system $G B_e$ in index $e+d$, using zero at smaller indices. Then
  $ r_K+r_D=r_B, quad b(K)+b(D)<=b(B)+d r_D. $
  Their fibers agree in the cofinite limit with the kernel on $B(P)$ and the image $G(P)B(P)$, respectively, in rank distance.
]

#proof[
  The kernel system is saturated by scalar cancellation. Set $c=sup_P r(G(P)B(P))$. As in #xr("degree-loss"), any term defining $D_f$ has rank at most $f c$ by evaluation at $f$ points avoiding the multiplier. Conversely $D(P)$ contains $G(P)B(P)$ by passing to the limit of the individual evaluations. Thus $r_D=c$. Also $K(P) subset.eq B(P) sect kerop G(P)$, so $r_K<=r_B-c$.

  The inequality $r(K_e)+r(D_(e+d))>=r(B_e)$ proves the reverse rank inequality after division by $e$ and passage to the limit. Cancelling linear terms as before proves the bound for $b$. Finally for any $e+d$ distinct points,
  $ r(B_e)-r(K_e)=r(G B_e)<=sum_P r(G(P)B(P)). $
  Hence the sum of the defects $c-r(G(P)B(P))$ on any finite set is at most $d c+b(B)$, by enlarging the set if necessary. This proves the cofinite assertion for the image and, by rank-nullity and the inclusion, also for the kernel.
]

#thm([Extension to the function field],key:"moving-field")[
  The lattices $cal(M)_a$ form a ranked linear geometry over $K(t)$. Constant families give an isometric embedding of the original linear geometry, compatible with matrices over $K$. In particular the construction gives an abelian category of subquotients over $K(t)$.
]

#proof[
  Compute images by #xr("polynomial-matrices"). Compute inverse images by intersecting the graph relation with the condition on the output, then projecting. These operations agree with the pointwise ones in the cofinite limit in rank distance. Indeed each finite operation on fibers is nonexpanding in a single argument, and the exceptional poles of scalar matrices are finite. This proves independence of representatives, the linear identities, the rank axioms and the required continuity by checking them on fibers and taking limits.

  Extend to the completion. Constant families are given by independent copies of the same subspace on every coefficient and clearly have the asserted properties. Now apply #xr("realization") and #xr("abelian") to the new scalar field.
]

Thus one can first work on ordinary schemes with sections of a trivial bundle, then regard varying subspaces as linear objects over the generic point. The inverse passage includes a specialization map at every rational point. Its metric control is built into the generic rank.

#source[Compare the systems, rational saturation and coefficient decomposition in project 11, #raw("M48645.w889322"), the construction #raw("M27842.w657597") and the families in #raw("M57330.w775528"). Here the geometry is developed in every arity. The polynomial matrix calculation explains how the generic scalar field acts.]

#problems[
#exercise([A divisor of contact])[
  For two lines in a trivial plane given by pairs of relatively prime homogeneous polynomials, interpret the loss in #xr("degree-loss") by factoring the determinant over an algebraically closed field. Use the same normalization of rank in the ambient space and in all the jet spaces.
]

#exercise([The graph of a rational function])[
  Show that the moving line with equation $y=t x$ has the expected value at infinity as a line in a plane, even though the scalar $t$ has a pole. What happens there to projection onto the first coordinate?
]
]
