#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= Saturation and reduction <ch-purity>

#intro[Take a line in a vector space over $QQ_p$. Its intersection with the standard lattice is a saturated module of rank one. The reduction of this module is a line in the residue space. Two different lines may have the same reduction. We will prove a continuous version of these statements and give an exact formula for the amount of information lost at each precision.]

== Length as a function of precision <sec-index>

Use the ring $R$ and the field $K$ of #xr("sec-complete-scalars"). In each arity restrict attention to profiles $P<=O$. For $h>=0$ write $P_h=P^(-h)$, regarded as a subobject of the band from $O_(-h)$ to $O$. Denote length in this band by $lambda_h$. Set
$ F_h (P)=lambda_h (P_h)=ell(P^(-h))+m h. $
Thus $0<=F_h (P)<=m h$. In the local case with $h$ an integer this measures the image in the analogue of a quotient modulo $p^h$. The real values of $h$ are equally important.

#lem([Convex growth],key:"convex-growth")[
  For $a,h>=0$ we have
  $ F_(a+h) (P)-F_a (P)=F_h (P[a] sect O). $
  In particular $F_h (P)$ is increasing and convex in $h$. The limit
  $ r(P)=lim_(h arrow.r infinity) frac(F_h (P),h) $
  exists in $[0,m]$, and for each fixed $h$ the displayed increment tends to $h r(P)$ as $a arrow.r infinity$.
]

#proof[
  Reducing the longer band to the shorter one has kernel the part between $O_(-a-h)$ and $O_(-a)$. On $P_(a+h)$ this kernel is $P_(a+h) sect O_(-a)$ modulo the lower floor, of length equal to the difference on the left. Translation by $a$ identifies its length with the right side by #xr("profile-complete"). The right side increases with $a$, since $P[a]$ does. The increment lies between zero and $m h$, which gives continuity and convexity. The secant slopes from zero increase and are bounded. For any fixed positive step, the limiting slope on successive intervals of that length agrees with the limit of their averages, hence with $r(P)$. Monotonicity removes the restriction to a discrete sequence.
]

#defn([Saturation, purity and index],key:"pure")[
  For $P<=O$ put
  $ sat(P)=⋁_(a>=0) (P[a] sect O). $
  Call $P$ *pure* when $P=sat(P)$. Define its deficiency at precision $h$ and its total index by
  $ iota_h (P)=h r(P)-F_h (P), quad
    iota(P)=sup_(h>=0) iota_h (P). $
  Our index is a length, measured at a finite prime in units of $log p$ in the global sum. It may be infinite.
]

The join exists componentwise. Indeed it is increasing in each bounded band and the limits are compatible by continuity of reduction. We call the leading coefficient $r$ the rank at infinite precision.

#prop([Purity criterion],key:"purity-criterion")[
  Saturation is the smallest pure profile above $P$, and
  $ F_h (sat(P))=h r(P), quad
    iota(P)=rel(sat(P),P). $
  The deficiencies increase to $iota(P)$ and are $o(h)$ as $h$ tends to infinity. The following are equivalent.
  + $P$ is pure.
  + $P sect O_(-t)=P[-t]$ for all $t>=0$.
  + $F_h (P)=h r(P)$ for all $h>=0$.
  + $iota_h (P)=0$ for some $h>0$.
]

#proof[
  The length formula follows from #xr("convex-growth") by passing to the increasing limit at each floor. In particular $r(sat(P))=r(P)$. Applying the formula twice and using strictness at every floor gives idempotence and hence minimality. The relative length formula follows from #xr("profile"). Every increment of $F$ is bounded above by its asymptotic slope times the increment in height. This proves that the deficiency is nondecreasing, with the sublinear growth clear from the definition of $r$.

  The second condition translates into $P[t] sect O=P$. It is equivalent to the first since all these profiles contain $P$. The third is equivalent by the length formula and strictness. Finally, the nonnegative deficiency is concave and increasing from zero. If it vanishes at one positive argument it vanishes identically.
]

#ex([Smith invariants])[
  If $P=H O$ for an integer matrix with nonzero Smith invariants $q_i$, then
  $ r(P)=rk_QQ H, quad iota_h (P)=sum_i min(h,nu(q_i)), quad
    iota(P)=sum_i nu(q_i) $
  by #xr("band-elementary"). At a prime, saturation removes the nonzero powers of $p$ after diagonalization. In the full square case the index is $v_p (det H)$.
]

== The defect of a pullback <sec-pure-pullback>

Suppose $P,Q$ are pure, of possibly different arities. Let $H$ be a matrix over $R$ from the coordinates of $P$ to those of $Q$. Set
$ U=P sect H^(-1) Q, quad T=H P+Q. $
Here the two operations are the integral ones of #xr("ch-profiles"). We also have the naive solution $V_h=P_h sect H^(-1)Q_h$ inside the band. In general $U_h<=V_h$ is strict.

#thm([Exact defect formula],key:"defect-pullback")[
  The profile $U$ is pure and
  $ r(U)=r(P)+r(Q)-r(T), quad
    lambda_h (V_h)-lambda_h (U_h)=iota_h (T). $
  Thus the defect of solving and then reducing is exactly the deficiency of an image.
]

#proof[
  By rank-nullity in the band,
  $ B_j:=lambda_j (V_j)=j(r(P)+r(Q))-F_j (T). $
  For $j>=h$ the kernel of reduction from $V_j$ to the band of width $h$ is the translate by $-h$ of $V_(j-h)$. Indeed an element of the kernel lies in $O_(-h)$ modulo $O_(-j)$, and $H$ sends that layer into itself. Intersecting the conditions from $P$ and $Q$ with that layer gives the translates by $-h$ of the two conditions at width $j-h$, by the second criterion of #xr("purity-criterion"). Translations commute with the restricted operations. The kernel therefore has length $B_(j-h)$.

  The image of $V_j$ in the shorter band has length $B_j-B_(j-h)$. Let $j$ tend to infinity. By #xr("stable-solution") the images decrease to $U_h$. By #xr("convex-growth") their lengths converge to
  $ h (r(P)+r(Q)-r(T)). $
  This holds at every width $h$, proving purity and the rank formula. Subtract this length from $B_h$ to obtain the defect.
]

#cor([An exact distance formula],key:"defect-distance")[
  Write $P ∨ Q=sat(P+Q)$ for the join in the ordered set of pure profiles. Then $r$ is modular on this set. With
  $ rho_infinity (P,Q)=r(P ∨ Q)-r(P sect Q) $
  and $rho_h$ the length distance in the band, we have
  $ rho_h (P_h,Q_h)=h rho_infinity (P,Q)-2 iota_h (P+Q). $
  The metric $rho_infinity$ is complete. The pure profiles constitute a complete modular lattice in each arity.
]

#proof[
  Use #xr("defect-pullback") with $H=I$. The actual join has rank $r(P+Q)$ by #xr("purity-criterion"). In the band the sum falls short of the reduced pure join by $iota_h (P+Q)$ while the intersection exceeds the reduced meet by the same amount. This proves the identity.

  It follows that $rho_infinity$ is the supremum, and also the limit as $h$ tends to infinity, of $rho_h slash h$. This proves separation and the triangle inequality. A Cauchy sequence converges at each floor. The limit is a profile with lengths proportional to $h$, so it is pure. The uniform Cauchy bound passes to the limit in every normalized band, proving convergence in the asserted metric. Modularity of the lattice follows from modularity and strictness of the rank. For instance when $A<=C$ the inclusion $A ∨ (B sect C)<=(A ∨ B) sect C$ has equal ranks on both sides by two applications of modularity. The complete lattice assertion follows as in #xr("lattice-complete").
]
== The generic fiber <sec-pure-field>

We can now explain in what sense the pure profiles are subspaces over $K$. In the concrete realization they are integral submodules of $O$. To pass to the generic fiber we retain them as representatives but change the image operation.

#defn([Generic image],key:"generic-image")[
  For $P$ pure and $M$ over $K$, choose a nonzero $q in R$ for which $q M$ is integral over the valuation ring, that is, all its entries are in $R$. Put
  $ M_* P=sat((q M)P). $
  For a matrix $H$ over $R$ take the inverse image in the generic fiber to be $O sect H^(-1)Q$ on a pure $Q$. For an arbitrary $K$-matrix first clear denominators.
]

The image is independent of the denominator. Indeed $sat(c P)=sat(P)$ for $0!=c in R$, since $c$ acts by a downward translation and the increasing union defining saturation is cofinal after a fixed translation. For inverse images, if $z in O$, then $H z in O$ and $c H z in Q$ is equivalent to $H z in Q$ by purity. A common denominator now handles both choices. The inverse image is pure by #xr("defect-pullback").

#thm([The linear structure at infinite precision],key:"pure-field")[
  With the generic image and inverse image, and with rank $r$, the pure profiles obey the linear identities of $K$-subspaces and the rank axioms of #xr("rank-axioms"). They admit a faithful representation by distinguished subspaces of a $K$-vector space of mass one. This second representation interprets their pure joins as vector space sums.
]

#proof[
  Direct sums are pure by addition of the lengths, and rank-nullity is #xr("defect-pullback") with $Q=0$. The unary object $O$ has rank one. We give details for the field identities because denominators cannot in general be inverted in a finite band.

  First take any finite expression in named pure predicates, using sums, intersections, direct sums, integral matrix images and inverse images. Evaluate it in the pure lattice and also naively in the band of width $h$. The distance in that band between the two answers, the first reduced to the band, is $o(h)$ as $h$ tends to infinity. This follows by induction. For a sum or an image the extra error is a deficiency $iota_h$ by #xr("purity-criterion"). For an intersection or inverse image it is the deficiency in #xr("defect-pullback"). A direct sum adds distances. The preceding errors pass through each single operation by contraction. Thus an arbitrary fixed expression still gives a sublinear error.

  We explain why a universal field inclusion between two such integral expressions $E,F$ holds to within bounded error on every band. Write both as systems with witnesses, ordinary homogeneous equations and membership conditions in the named subspaces of tuples. Take the free $K$-space on the letters of $E$ modulo its equations. Interpret each named predicate by the span of the tuples specified to lie in it in $E$. In this model the distinguished output of $E$ has witnesses for $F$ by the assumed inclusion. As in #xr("finite-pp"), these witnesses are linear combinations of the original letters. Their equations hold modulo the original equations, and each required predicate tuple is a linear combination of specified tuples modulo those equations.

  Multiply this finite certificate by a common nonzero $c in R$ clearing all coefficient denominators, including those in the combinations of equations. In an arbitrary $R$-module the certificate now proves
  $ c E subset.eq F $
  for submodule predicates. This claim also allows several occurrences of a predicate and predicates in higher arities. All these tuples are multiplied by the same $c$. Apply the inclusion to the band, where the kernel of multiplication by $c$ in $m$ output coordinates has length at most $m nu(c)$ by #xr("complete-ring") and #xr("band-elementary"). The directed difference from $E$ to $F$ is therefore at most that constant.

  Combining the sublinear and bounded errors and dividing by $h$ proves the generic inclusion, since the normalized directed differences tend to the generic ones by #xr("defect-distance") and the rank identity. For expressions over $K$, replacing each matrix separately by an integral multiple leaves its image and inverse image on field subspaces unchanged, and implements exactly #xr("generic-image") on pure profiles. This gives all the required identities. Apply #xr("realization") to these operations.
]

#rem([Two representations])[
  In #xr("local-realization") a profile represents an actual integral submodule, and its sum with another is the integral sum. In #xr("pure-field") the same pure object represents a subspace in a second linear category. Its sum there is saturated. The two representations play the roles of an integral model and its generic fiber. The construction works even when there is no preferred basis in either representation.
]

#source[The fields of project 11, #raw("M12628.w530795"), are purity, rank preservation, direct sums, integral pullbacks and an inclusion on images. The construction of such a map from equality of the generating image ranks is #raw("w195259") in that file. The distinction between an ordinary join and its saturation is explicit in #raw("w368118"). We have constructed the generic target for that comparison.]

== The special fiber <sec-red>

Fix the prime case and use the band of width one. Its unary object has mass one, and its operations are linear over $Fp$ by #xr("band"). The construction gives a reduction map
$ modp_p P=P_1 $
from the pure representatives of generic subspaces to residue subspaces. This map is monotone, rank preserving and compatible with direct sums. It is nonexpanding for the rank metric by #xr("defect-distance").

#thm([Specialization of an image],key:"specialization")[
  For $H$ over $Zp$, write $overline(H)$ for its residue matrix. There are an inclusion and a bound
  $ overline(H) modp_p P subset.eq modp_p (H_* P), $
  $ r_1 (modp_p (H_* P))-r_1 (overline(H)modp_p P)
       =iota_1 (H P)<=iota(H P), $
  where $r_1=lambda_1$. The following conditions on two pure objects $P,Q$ of the same arity are equivalent.
  + Their integral sum $P+Q$ is pure.
  + Reduction preserves their join.
  + Reduction preserves their intersection.
  + Reduction preserves their distance.
]

#proof[
  The first subspace is the band image of the integral profile $H P$, and the second is that of its saturation. The deficiency is their length difference. For a pair use #xr("defect-pullback") and #xr("defect-distance"). Each of the last three conditions is equivalent to $iota_1 (P+Q)=0$, which suffices by #xr("purity-criterion").
]

#ex([Two lines and a valuation],key:"lines-index")[
  Choose two different lines $D,E$ in $Qp^2$ with primitive integral generators $v,w$. Each map $z ↦ v z$ or $z ↦ w z$ on $O$ is a split inclusion over $Zp$, with pure image by a change of integral coordinates. Write $P,Q$ for the images and $a=v_p (det(v,w))$. By the two elementary divisors, one a unit,
  $ iota_h (P+Q)=min(h,a), quad
    rho_h (P_h,Q_h)=2(h-a)_+. $
  Thus the entire initial interval of coincidence of the two reductions has length $a$. In the usual normalization the chordal distance of the corresponding points of $bb(P)^1 (Qp)$ is $p^(-a)$. Indeed it is the absolute value of their determinant divided by their two maximum norms, both one.
]

The residue rank can be transported to $Fbar_p$ by restriction of scalars over finite subfields and passage to their union. For clarity, repeat each predicate $d$ times for $FF_(p^d)$ and expand multiplication matrices over $Fp$. Divide all resulting ranks by $d$. Basis changes act by simultaneous conjugation and the tower rule makes the values compatible. This part of #xr("ch-extensions") needs no assumption of independence on the residue rank. It preserves ranks of all expressions already defined over $Fp$. We make no claim here that arbitrary independent residue blocks satisfy the external product axiom after scalar extension.

#problems[
#exercise([Saturation of a line])[
  For a vector $v in ZZ_p^m$ whose coordinates generate $p^a ZZ_p$ show that the integral image of $v$ is the translate by $-a$ of a pure rank-one profile. Compute its deficiency at every precision.
]

#exercise([Chordal geometry])[
  Deduce the strong triangle inequality for the chordal distance on $bb(P)^1 (Qp)$ from equality of the reductions at an arbitrary precision. Express the corresponding statement for any two pure profiles of a fixed rank that agree up to precision $h$.
]

#exercise([Sensitivity to the field])[
  For $M=diag(1,p)$ consider two operations on a pure line, generic image followed by reduction and reduction followed by the residue matrix. Classify the lines on which the two agree.
]
]
