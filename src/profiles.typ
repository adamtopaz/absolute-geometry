#import "style.typ": *
#let rel=math.op("rel")

= Limits of integral subobjects <ch-profiles>

#intro[On a finite interval of heights we already have an additive length. A subspace of smaller rational rank will have infinite codimension if we follow it down through all the intervals. To keep such objects we record their images at every floor. The essential point in constructing a category is to treat the existential quantifiers in a system of linear equations correctly.]

== Compatible reductions <sec-profiles>

Continue with the degree lattice $cal(L)^f_m$ of #xr("ch-integral"). For $d<=a$ write $pi_(d a) S=S+O_a$ for the reduction of $S>=O_d$ to the floor $a$. This is a contraction for the directed difference. It commutes with further reduction. We will also write $pi_a$ when the initial floor is clear.

#defn([Profile],key:"profile")[
  A profile $P$ in $m$ coordinates is a family of lattices $P^a in cal(L)^f_m$ satisfying
  $ O_a <= P^a, quad pi_a P^d=P^a quad (d<=a). $
  The order is componentwise. Write $cal(C)_m$ for the profiles, and $cal(C)_m (b)$ for those satisfying $P^a<=O_b$ for $a<=b$. In the latter case $P^a=O_a$ for $a>=b$. For $P,Q$ of the same arity define
  $ rel(P,Q)=sup_a delta(P^a,Q^a), quad
    rho(P,Q)=rel(P,Q)+rel(Q,P). $
]

Here the superscript records the floor, never a power. When writing a direct power of a lattice we specify the number of coordinates in words. The expression in the supremum increases as the floor descends. The value $+infinity$ is allowed. The zero profile has components $O_a$.

Any lattice $S$ of finite degree defines a profile by $S^a=S+O_a$. This identifies it isometrically with its image since $S+O_a arrow.r S$ as $a arrow.r -infinity$ by #xr("lattice-tails"). The translation and matrix image of an arbitrary profile are given by
$ (P[t])^a=P^(a-t) [t], quad
 (H P)^a=H P^a+O_a. $
Images are compatible with reduction because integral matrices preserve floors. Translation is an order isomorphism. For $t>=0$, $P<=P[t]$ follows by increasing the offsets on $P^(a-t)$ and adjoining $O_a$. Sums and direct sums are componentwise.

#prop([Two limits],key:"profile-complete")[
  The extended metric $rho$ is complete. Every profile is the limit of profiles with a finite upper bound. Explicitly the truncation $P_(<=b)$ has
  $ (P_(<=b))^a=P^a sect O_b quad (a<=b), quad
    rho(P,P_(<=b))=delta(P^b,O_b) arrow.r 0 $
  as $b arrow.r infinity$.
]

#proof[
  A Cauchy sequence has a limit in the finite degree lattice at each floor. The compatibility identities are closed. The Cauchy bound holds simultaneously at every floor, so taking componentwise limits gives convergence for $rho$ too.

  The indicated truncation is compatible by modularity, since $O_a<=O_b$. At every $a<=b$ its deficiency in $P^a$ is $delta(P^a,O_b)=delta(P^b,O_b)$. For $b>=0$ this is $delta(P^0,O_b)$, which tends to zero by #xr("lattice-tails").
]

#ex([Why intersection requires care])[
  In $ZZ_p^2$ take the two lines spanned over $ZZ_p$ by $(1,0)$ and $(1,p)$. Their reductions modulo $p$ coincide while their intersection is zero. Even modulo $p^k$ the intersection need not be zero, but its image modulo a fixed $p^l$ vanishes as soon as $k>l$. We must keep only those approximations that survive passage from arbitrarily deep floors.
]

== Stable solutions of equations <sec-stable-solution>

Fix a ceiling $b$. At a floor $a<b$, #xr("band") gives a lattice of subgroups in all arities with unary object $O_b slash O_a$. In a finite linear question over $ZZ$ allow arbitrary named predicates $P in cal(C)_m (b)$ on tuples, interpreted by $P^a$. Evaluate a formula $E$ at that floor, with all variables including auxiliary ones in the indicated band, and write $E_a$ for its answer. This notation denotes an ordinary finite application of the subgroup operations.

#defn([Stable solution],key:"stable-solution")[
  The stable answer to $E$ has component
  $ E^a=lim_(d arrow.r -infinity) pi_a E_d quad (a<b). $
]

As $d$ decreases, the images decrease. Indeed reductions take witnesses for a homogeneous system to witnesses at the higher floor. This assertion also follows by induction on sums, intersections, restricted inverse images and projections in #xr("band"). The limit exists in the finite interval and commutes with reduction by continuity. Thus we obtain a profile. A named predicate, a sum or a matrix image of named predicates already has compatible naive answers.

#thm([Elimination and stability commute],key:"stable-composition")[
  Using the stable answer to one question as a predicate in another gives the same stable result as expanding the inner question with its witnesses. Consequently all universally valid identities and inclusions of linear subgroup formulas hold for these operations.
]

#proof[
  Write $E$ for the inner question and $F$ for the outer one. Use $F_a (U)$ to denote evaluation at $a$ with the extra predicate $U$. The stable inner result satisfies $E^d<=E_d$. Monotonicity therefore gives one inclusion after applying $F_d$, reducing and taking the limit.

  For the other, fix $d<=c<=a<b$. Projection of the full witness system to floor $c$ gives
  $ pi_a F_d (E_d) <= pi_a F_c (pi_c E_d). $
  First let $d$ decrease without bound. At the fixed floor $c$ all operations in $F_c$ are continuous for the band metric. The right side tends to $pi_a F_c (E^c)$. Then let $c$ decrease without bound. This is the reverse inclusion. Repeating the argument handles any finite number of inner predicates.

  A universal linear inclusion holds on each band by #xr("band"). It passes to the reductions and the decreasing limits. The first assertion permits any parenthesization of the operations.
]

In particular intersection is given by the stable value of the ordinary intersection, and is the greatest common lower bound. Similarly $P sect H^(-1)Q$ is the largest profile $S<=P$ with $H S<=Q$. When all variables are constrained by fixed bounded predicates, raising the ceiling gives the same answer. One can check this at each finite floor, since the same tuples of representatives are then permitted. In particular this holds for images, intersections, restricted inverse images and direct sums of bounded inputs.

#prop([Relative length],key:"rel-profile")[
  For arbitrary profiles and integral matrices,
  $ rel(P,Q)&=rel(P,P sect Q)=rel(P+Q,Q), \
    rel(P,R)&=rel(P,Q)+rel(Q,R) quad (R<=Q<=P), \
    rel(H P+Q,Q)&=rel(P,P sect H^(-1)Q). $
  The operations on bounded inputs extend to all profiles, preserving the linear identities with restricted variables.
]

#proof[
  First work at one ceiling. Sums and images are componentwise and nested increments add before taking the increasing limit of lengths. Put $U=P sect H^(-1)Q$, with naive answer $U_d=P^d sect H^(-1)Q^d$. Since $U^d<=U_d$, #xr("floor-exact") gives
  $ delta(H P^d+O_d,Q^d)=delta(P^d,U_d)<=delta(P^d,U^d). $
  For the reverse bound at fixed $a$ use
  $ delta(P^a,pi_a U_d)<=delta(P^d,U_d) quad (d<=a). $
  Let $d$ decrease without bound, then take the supremum over $a$. This proves the image identity. Use $H=I$ for the intersection assertion.

  The proofs of contraction in #xr("finite-degree-complete") now apply to the bounded profiles, with extended distances. For example varying $Q$ in a restricted inverse image changes the result by at most the change in $Q$. Truncation by #xr("profile-complete") extends the operations continuously to all profiles. The identities pass to the limit, since relative length changes by at most the sum of the two metric changes, by the triangle inequality. The finite linear identities with restricted variables hold on any common truncation and thus in the limit as well.
]

#cor([Compatibility with finite degree],key:"L-into-C")[
  On $cal(L)^f_m$ the profile operations agree with the restricted operations of #xr("floor-exact"). Every nonzero integer $q$ acts on profiles by
  $ q P=P[-nu(q)]. $
]

#proof[
  For finite degree inputs, sums and restricted images agree by the formula with floors. The profile of the finite degree restricted inverse image is contained in the corresponding profile solution. Their lengths relative to the source coincide by the two exactness identities. They are finite, so strictness gives equality. Finally use #xr("scalar-lattice") on $P^(a+nu(q))$ and reduce to $a$ after multiplication. Its image agrees at $a$ with that of $P^a$ because $q O_(a+nu(q))+O_a=O_a$.
]
