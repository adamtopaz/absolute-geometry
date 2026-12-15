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
== The local field acts <sec-complete-scalars>

Put $(R,K)=(Zp,Qp)$ in the local case and $(R,K)=(QQ,QQ)$ for the trivial valuation. Extend $nu$ to $K^times$ by the ordinary valuation in the first case and by zero in the second.

#thm([The coefficient ring of the bands],key:"complete-ring")[
  One can use matrices over $R$ in the bounded solution calculus, and in the restricted operations and relative length identities on $cal(C)$. For every nonzero $q in R$,
  $ q P=P[-nu(q)]. $
]

#proof[
  At $p$ choose an integer $n>=b-a$. By #xr("band-elementary") the band $[O_a,O_b]$ is killed by $p^n$. A matrix over $Zp$ therefore acts through $ZZ slash p^n ZZ$. Any integral lift gives the same operations on the band, including restricted inverse images. These actions commute with reduction of the band, since the same lift can be used on a finite set of bands by taking $n$ large enough. In particular they commute with translations, using the same lifts at translated heights. All the arguments involving limits in #xr("stable-composition") and #xr("rel-profile") apply unchanged. For $q!=0$ first remove its unit factor, which acts invertibly on each designated subgroup and preserves it. Then use #xr("L-into-C").

  For the trivial valuation, every nonzero integer acts as an automorphism of the band. Surjectivity and zero kernel follow from #xr("band-elementary") and rank-nullity. The same integer maps every distinguished subgroup onto itself by #xr("scalar-lattice"). Thus there is a rational action, compatible with reduction, and one may clear denominators in every system of equations.
]

#thm([A concrete local space],key:"local-realization")[
  There is a $K$-vector space $V$ with distinguished $R$-submodules of $V^m$ representing the profiles in every arity. The representation is faithful, represents zero by zero and preserves the sums, intersections, direct sums, matrix images and restricted inverse images above. Every tuple in $V^m$ belongs to some profile. Under this interpretation the image by multiplication by $q in K^times$ is translation by $-nu(q)$.
]

#proof[
  We give the changes needed in the witness construction of #xr("realization"). Work over $R$. The finite constraints $P_J$ on formal letters are profiles. Declare a linear expression $A v_J$ to belong to $U$ if $A P_J<=U$. This uses only a matrix image of a profile. Given a request $A v_J in H U$, extend every current constraint $P_D$ with $J subset.eq D$ by the subobject of $P_D ⊕ U$ on which
  $ A v_J-H y=0. $
  Its projection to the old coordinates is $P_D sect A_J^(-1)(H U)$, where $A_J$ selects and acts on the coordinates of $J$. This equals $P_D$ by the declaration. Compatibility with dropping old coordinates outside $J$ is the projection identity used in #xr("realization"). Both identities concern variables restricted to profiles, so #xr("rel-profile") applies.

  Adjoin the witnesses and quotient by the expressions declared zero as in that proof. Each tuple of the resulting $R$-module belongs to a profile, namely the image of a constraint on its finitely many letters. For faithfulness take the *direct sum* over the failed inclusions, interpreting each profile by the direct sum of its interpretations. Every tuple still belongs to a profile, by adding its finitely many component bounds in the lattice. A witness can be taken with the same finite support. The resulting representation preserves all the stated operations.

  Multiplication by a nonzero $q in R$ is injective. Indeed the kernel on a profile is itself a profile $T$, and $T[-nu(q)]=q T=0$ forces $T=0$. It is surjective because each tuple in $P$ has a preimage in $P[nu(q)]$. Thus the module is naturally a vector space over $K$. Taking inverse images under the bijection $q$ gives the assertion also for fractional scalars.
]

Real translation of profiles need not come from scalar multiplication on the representing space. At the prime $p$, multiplication by $p$ realizes precisely one unit of downward translation. The intermediate real levels are additional structure.

#cor([Rational operations],key:"K-ops")[
  Matrix images and restricted inverse images by $K$-matrices preserve profiles. They have the same relative length identity as in #xr("rel-profile"). If $A$ is injective on the coefficient coordinates, the entire inverse image $A^(-1)P$ is a profile.
]

#proof[
  Clear the denominators and use the fact that common translation preserves relative length. For the last assertion choose a left inverse $B$ over $K$. Then $A^(-1)P$ is contained in the profile $B P$. This supplies the needed restriction.
]

== Allowing unrestricted variables <sec-free-directions>

The whole vector space $V$ cannot be a profile. Otherwise it would contain every $O_t$ and its component at floor zero would have degree at least $t$ for every positive $t$. This observation controls the passage to unrestricted equations.

For a coefficient subspace $D subset.eq K^m$ write $D(V)$ for the image of a basis matrix for $D$ on a power of $V$. This depends only on $D$. Enlarge the distinguished subgroups by allowing
$ X=D(V)+P, quad P in cal(C)_m. $
Let $pi_D$ be any surjective coefficient matrix with kernel $D$.

#prop([Free directions],key:"ambient")[
  The enlarged collection is closed under all finite linear operations over $K$, including unrestricted inverse images. The space $D=D_X$ is determined by $X$. On this collection set
  $ rel(X,Y)=cases(
    rel(pi_(D_Y) X,pi_(D_Y) Y) & D_X subset.eq D_Y,
    infinity & "otherwise".
  ) $
  In the first line the arguments on the right are profiles. This definition is independent of choices. It gives a complete extended metric after symmetrization, with the identities in #xr("rel-profile") and with zero directed length precisely for inclusion.
]

#proof[
  No profile contains $D(V)$ for a nonzero $D$, since one of its coordinate projections would contain $V$. Hence every coefficient subspace $E$ with $E(V)<=X$ lies in $D$, as seen by applying $pi_D$. This gives uniqueness and monotonicity. An invertible $K$-matrix preserves the relative length of two profiles by #xr("K-ops") applied also to its inverse. Thus a change of the quotient coordinates makes no difference.

  Sums, direct sums and images are immediate. For a $K$-matrix $H$, membership in $H^(-1)Y$ means that $pi_(D_Y) H z$ belongs to the profile $pi_(D_Y) Y$. Choose a complement to the kernel of this matrix. The preimage on the complement is a profile by #xr("K-ops"), and we add the whole kernel direction. Intersections follow by taking inverse images of direct sums by the diagonal. In particular the direction of an inverse image is the inverse image of the direction, and intersections take the intersections of directions.

  For nested triples relative lengths add. If one of the direction inclusions is strict in a nested chain, the length from the largest object to the smallest and one of the two partial lengths are both infinite. Otherwise take the common quotient. For the identity $rel(X,Y)=rel(X,X sect Y)$ the infinite case follows again from directions. If $D_X subset.eq D_Y$, pass first to the quotient by $D_X$. There $X$ becomes a profile. Imposing membership in $Y$ on it is the restricted inverse image of the profile modulo the remaining directions of $Y$. Apply #xr("K-ops") to this quotient map. The sum identity follows directly by quotienting by $D_Y$.

  For the matrix identity compare $rel(H X,Y)$ with $rel(X,H^(-1)Y)$. The condition for both direction inclusions is $H D_X subset.eq D_Y$. When it holds, pass to the induced matrix between the quotient spaces by $D_X$ and $D_Y$. The two expressions agree by the profile identity, with the input restricted to the image of $X$ in the first quotient. Otherwise both are infinite.

  Zero directed length now characterizes inclusion. The triangle inequality follows as for #xr("rank-calculus"), by bounding the two losses from $X$ to $X sect Y$ and from there to $X sect Y sect Z$. A Cauchy sequence eventually has one fixed direction. It converges by completeness of the profiles on the quotient. Taking a section of the quotient matrix gives an enlarged subgroup representing that limit.
]

#cor([Split matrices],key:"split-finite")[
  In the finite degree lattice images by split surjections over $R$ and inverse images by split injections over $R$ are again of finite degree. Both operations commute with translations.
]

#proof[
  If $H B=I$ over $R$, then $H O_a=O_a$. For $S$ above a floor $O_a$ the image $H S$ contains that floor and hence agrees with a restricted image. For general finite degree $S$ approximate by its truncations. Finite degree lattices form a closed subspace of profiles by completeness. For $R=Zp$ the restricted operation on a truncated input and with a fixed floor can be computed using an integral lift at sufficient precision. For $R=QQ$ clear denominators. Hence the argument applies over either ring. Finally $B^(-1)S=H S sect B^(-1)S$ because $H B=I$. Translation commutes with the operations on each band and therefore on their limits.
]

#source[The structures compared here are #raw("M03434.w961244"), #raw("M24585.w738040") and #raw("M52314.v556251") of project 11. The completion axiom follows because a monotone sequence of bounded total length is Cauchy. The sequence of reductions at nonpositive integral floors determines a unique profile by inserting all intermediate floors. The formulas in #xr("profile") and #xr("profile-complete") give the supremum and tail requirements. To restrict to integer matrices one simply forgets the additional matrix operations.]

#exercises()

#exercise([An unstable kernel])[
  Compute the kernel of multiplication by $p$ on each $ZZ_p slash p^n ZZ_p$. Find its image in each strictly shorter quotient. Relate the result to injectivity in #xr("local-realization").
]

#exercise([Two orders of limits])[
  Prove the stable composition assertion for a sum of two intersections directly. Specify which inclusion uses the intermediate floor $c$.
]

#exercise([Length on quotients])[
  Let $D_X subset.eq D_Y$ and $H$ be a matrix inducing an isomorphism on the two ambient coefficient spaces. Prove $rel(H X,H Y)=rel(X,Y)$ by two methods, one using the definition and one using the matrix identity.
]
