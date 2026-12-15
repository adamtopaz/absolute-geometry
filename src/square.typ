#import "style.typ": *

= The geometry of the square <ch-square>

#intro[On an ordinary scheme a regular function is a map to the affine line. On an absolute product that map must also choose where its coefficients live. We will compute all such functions on integral rectangles. The computation determines the open sets of the absolute square, the dimension of its topological space, and the line bundles obtained using multiplicative entries.]

== Rectangles <sec-rectangle>

For integral domains $A_i$, $1<=i<=m$ with $m>=1$, put
$ T=⨿_i P_(A_i), quad H=AS(T)= product_i^"abs" Spec A_i. $
Here $m$ indexes the marked factors, even if two of their rings happen to be the same. The superscript denotes the product over $Abs$. A rectangle is the subobject obtained by inverting a nonzero $f_i in A_i$ in each factor. We allow $f_i=1$. Its underlying ordinary rectangle, in this paragraph, means the product of the subsets $D(f_i)$ in the Cartesian product of the underlying topological spaces. This differs from applying the restriction functor $r$.

#lem([Descent on rectangles],key:"rect-descent")[
  Every covering sieve of $T$ at the first stage of #xr("sec-first-site") contains a family of rectangles whose underlying rectangles cover $product_i abs(Spec A_i)$. Such a family can be chosen by a finite succession of principal covers on individual factors.
]

#proof[
  Consider all tests that are coproducts of finitely many domain factors as above. Declare a sieve on any test to be good when its pullback along every arrow in $C^"op"$ from one of these tests contains a family of the indicated form. This is a topology. Refining a finite tree of principal covers at each leaf gives another such tree, proving transitivity.

  An arrow from such a test to an ordinary affine selects a factor and a ring map. Pulling a principal cover back along it gives a principal cover of that factor. Discard any zero covering functions. For nonzero covering functions the corresponding rectangles are actual pullbacks in $C^"op"$. Indeed a map into the product with that unit condition factors uniquely through the localized ring on the chosen mark by #xr("marked-points"). Thus all generators are good. Every such finite tree covers the underlying product because at each step the principal opens cover the chosen factor.
]

The domains ensure that two nonempty rectangles meet in a nonempty rectangle. They also give an injective map from every localized ring to its fraction field. These two observations are the reason we can calculate the result of sheafification explicitly.

#prop([Coordinates on a rectangle],key:"rect-coordinates")[
  For every ordinary ring $B$ there are canonical identifications
  $ Hom(H,iota Spec B) & = ⨿_i Hom_Ring (B,A_i), \
    Hom(H,Mcoef) & = A_1^bullet smash dots smash A_m^bullet. $
  In the second line the operation $smash$ on monoids is the product with all tuples having a zero entry collapsed to zero. In particular a map to $bb(A)$ is an element of exactly one of the rings, with its index specified.
]

#proof[
  By subcanonicity these are calculations in $Ezero$ at $T$. Before sheafification they are #xr("marked-points") and #xr("marked-coprod"). Replace all $A_i$ by their fraction fields to obtain one local test, called the generic test. On every rectangle the two presheaves in the assertion map injectively to their values at this test. These values survive sheafification by #xr("probe").

  A section of either sheaf is presented on a finite tree of rectangles by #xr("rect-descent"). All representatives agree at the generic test. In the first case this fixes the same factor everywhere. For each element of $B$ the resulting rational value lies in every localization of that factor occurring in the cover. These principal opens cover $Spec A_i$, so their intersection of rings inside $Frac A_i$ is $A_i$. The resulting map is a ring map by injectivity into the field. In the second case a generically zero entry gives zero everywhere. Otherwise each component is a nonzero element of its fraction field and the same intersection argument applies component by component. This constructs and proves uniqueness of a global representative in both cases.
]

#cor([Basic opens],key:"basic-rect")[
  The nonempty basic opens of $H$ are exactly the rectangles.
]

#proof[
  A principal restriction inverts an element of one ring by #xr("rect-coordinates"). For a nonzero element this gives another rectangle. Inverting zero gives the empty chart by the empty cover of the zero ring. Iterate and use the projections for the converse.
]

== The underlying topological space <sec-top-square>

For an ordinary scheme $X$ write $abs(X)$ for its underlying space. For the absolute schemes considered in this section we specify a space by identifying its lattice of open sets. All factors are nonempty and integral.

#thm([Product topology],key:"top-product")[
  Let $H$ be the absolute product of finitely many integral schemes $X_i$. Its opens are naturally the opens of the topological product $product_i abs(X_i)$. Under this identification the pullbacks of opens by the projections have their usual meanings.
]

#proof[
  First work on affine factors. Send a tuple $(x_i)$ to the probe given by the coproduct of $P_(ox_(X_i,x_i))$. By #xr("local-point") this has an $H$-point given by the indexed local maps. Its membership in a rectangle is exactly the usual membership of $(x_i)$. Since only the maximal sieve covers this probe, membership in a union is detected by membership in some member.

  Conversely, a covering of an ordinary rectangle by principal rectangles gives an epimorphic family on the corresponding absolute rectangle. We supply the refinement argument, as a topological covering by itself does not imply this for an arbitrary choice of site. For two factors write the covering as $U_alpha times V_alpha$. For a point $x$ of the first factor select finitely many indices containing $x$ in their first open whose second opens cover the second factor. This uses quasi-compactness of an affine scheme. The intersection of their first opens is a principal neighborhood of $x$. Select finitely many such neighborhoods covering the first factor. The cover by these neighborhoods followed by the chosen covers of the second factor refines the given covering.

  For more factors use the same argument with the product of the other factors, which is quasi-compact. Refine its finite rectangle covers by induction. When comparing two unions, intersect their constituent rectangles first. This proves that inclusion of the topological unions implies inclusion of the corresponding subobjects. The other direction follows from the local probes. Now use #xr("basic-rect"). For general integral schemes use affine open covers in each factor and glue. Overlaps are covered by smaller affine rectangles, on which the identifications agree.
]

#cor([Dimension],key:"top-dim")[
  If the $X_i$ have finite dimension, the topological dimension measured by chains of irreducible closed subsets is $sum_i dimm X_i$. In particular the arithmetic square has dimension two in this sense.
]

#proof[
  If $C$ is irreducible closed, it equals the product of the closures of its projections. Every basic neighborhood of a point in that product has all of its one-coordinate conditions meeting $C$. Irreducibility makes their finite intersection meet $C$. Conversely a product of irreducible closed subsets is irreducible by the rectangle basis. A strict chain must increase in some coordinate at each step, and chains of the maximal length can be obtained by increasing one coordinate at a time.
]

#ex([The arithmetic surface],key:"arithmetic-surface")[
  Write $eta$ for the generic point of $XZ$. There is one generic point $(eta,eta)$. The one-dimensional irreducible closed subsets are $braces(p) times abs(XZ)$ and $abs(XZ) times braces(q)$. The closed points are the pairs $(p,q)$ of rational primes. For example
  $ (eta,eta) rightsquigarrow (2,eta) rightsquigarrow (2,3) $
  is a chain of specializations. The inverse image of a rectangle along the diagonal is the intersection of its two factors. Thus the diagonal on underlying spaces has image $braces((x,x) : x in abs(XZ))$, a dense proper subset. Although the diagonal is defined by equality of the two maps, its image is not topologically closed.
]

This gives a useful warning about terminology. An equalizer in $Eabs$ is a subspace defined by an equation. There is no general principle here identifying such a subspace with a closed subset, or with an effective Cartier divisor. Our arithmetic intersections below will be computed by pulling equations back to ordinary schemes and measuring their lengths there.
== Rigidity of maps to ordinary schemes <sec-rigidity>

#thm([A single factor],key:"rigidity")[
  For $H$ as in #xr("top-product") and any ordinary scheme $Y$ the natural map
  $ ⨿_i Hom_Sch (X_i,Y) arrow.r Hom_(absSch)(H,iota Y) $
  is bijective. No separation hypothesis on $Y$ is needed.
]

#proof[
  A map on the right, followed by the structure map to $XZ$, chooses one index on each nonempty affine rectangle by #xr("rect-coordinates"). The index is constant on overlaps. Any two nonempty rectangles meet, since all factors are irreducible, so one index $i$ works everywhere.

  Pull back an affine open cover of $Y$ and refine it to a cover by nonempty affine rectangles. On each rectangle the map factors uniquely through the $i$-th factor by #xr("rect-coordinates"). To glue, consider two such rectangles and let $U$ be the intersection of their $i$-th opens. Their other opens have nonempty intersections. On each affine $W subset.eq U$ the two maps from $W$ to $Y$ agree after pulling back to the rectangle obtained with any fixed nonempty affine opens in those other intersections.

  This last pullback detects equality. For a point $w in W$ take the probe given by $ox_(W,w)$ in position $i$ and the generic fields in all other positions. By #xr("local-point") the two maps agree on $Spec ox_(W,w)$ for each $w$. They thus agree on points and on every stalk. This proves agreement on $U$. The $i$-th opens cover $X_i$ by #xr("top-product"), and the maps glue uniquely.
]

#cor([Endomorphisms of the square],key:"four-end")[
  The endomorphisms of $Sq$ are the identity, the interchange of factors, and the two maps through the diagonal obtained from the projections. In particular the only automorphisms are the identity and the interchange.
]

#proof[
  Each component is one of the two projections, since $XZ$ has only its identity as an ordinary endomorphism. All four ordered pairs are distinct on a probe with two marks.
]

The theorem gives a reason to study correspondences. A map to an ordinary affine line must choose one additive structure. The entry monoid permits a comparison between several structures at once.

== Functions, bundles and cohomology <sec-bundles>

Let $B=product_i abs(X_i)$ and denote the projections by $pi_i$. On the lattice of opens of $H$ we have a sheaf of rings $ox_i$ for each index. Its sections on $U$ are maps $U arrow.r bb(A)$ over the $i$-th map to $XZ$. Write $Mcoef_H (U)=Hom(U,Mcoef)$. These assignments are sheaves because a cover of an open gives a jointly epimorphic family of subobjects.

#prop([The structure sheaves],key:"structures")[
  Under #xr("top-product"),
  $ ox_i iso pi_i^(-1) ox_(X_i), quad
    Mcoef_H^times iso product_i pi_i^(-1) ox_(X_i)^times. $
  At a tuple $(x_i)$ the stalk of $Mcoef_H$ is the product of the local multiplicative monoids $ox_(X_i,x_i)^bullet$ with tuples having any zero entry collapsed to zero.
]

#proof[
  On the basis of affine rectangles the description follows from #xr("rect-coordinates"). A nonzero tuple is a unit exactly when all its entries are units. Taking the filtered colimit over shrinking rectangles proves the stalk assertions, hence the displayed isomorphisms.
]

For clarity we give the cohomological consequence in full. This is ordinary sheaf cohomology on the topological space $B$. No purity or trace theorem for an absolute cohomology theory will be assumed.

#lem([The generic section],key:"generic-section")[
  For a sheaf $F$ of abelian groups on $abs(X_i)$ and any $r>=0$ one has
  $ H^r (B,pi_i^(-1) F) iso H^r (abs(X_i),F). $
]

#proof[
  The other factors have generic points. Inserting them gives a continuous section $s$ of $pi_i$. The map $pi_i^(-1) F arrow.r s_* F$ induced by adjunction is an isomorphism. Indeed every neighborhood rectangle of a tuple $x$ meets the section in its entire $i$-th open. Thus the stalk of $s_* F$ at $x$ is $F_(x_i)$. This argument shows that $s_*$ is exact. It also preserves injectives as the right adjoint of the exact functor $s^(-1)$. Use an injective resolution and the equality of global sections under $s_*$.
]

#thm([Bundles with one mark and multiplicative lines],key:"product-pic")[
  Pullback identifies vector bundles on $X_i$ with locally free $ox_i$-modules of finite rank on $B$. A multiplicative line on $H$ means an $Mcoef_H^times$-torsor on $B$. The group of their isomorphism classes is
  $ H^1 (B,Mcoef_H^times) iso ⨁_i Pic(X_i). $
]

#proof[
  Restriction to the generic section recovers every pulled-back bundle. For a locally free $ox_i$-module $E$, the adjunction map $E arrow.r s_* s^(-1) E$ is an isomorphism. To check it, take a rectangle on which $E$ is free. Its intersection with the section is the corresponding $i$-th open, so the stalk calculation of #xr("generic-section") applies to every component. The assertion follows from $s_* iso pi_i^(-1)$ on sheaves from the base, and this also identifies bundle maps. For lines use #xr("structures"), #xr("generic-section") and the usual identification of $H^1$ of the unit sheaf with the Picard group by transition functions.
]

#ex([What one line can record])[
  On the arithmetic square both ordinary Picard groups vanish by unique factorization. Every multiplicative line in the stated sense is trivial. On $bb(P)^1_ZZ boxtimes bb(P)^1_ZZ$ the two degrees of the pullbacks of $ox(1)$ are independent. The line group alone carries no extra term for the comparison of the two additive structures. A comparison requires extra data even on a trivial bundle.
]

== Equations in operations <sec-eq-ops>

There is also an equation which keeps track of the operation itself. Let $U_n$ be the sheaf of $n$-ary operations. At the first stage it is the sheafification of $T |-> T(n)$. It is an affine chart, since before sheafification this functor is represented by the free operad under $D$ with interchange on one $n$-ary generator and no marks. For an integer tuple $a in P_ZZ (n)$ there is an evaluation $ev_a:XZ arrow.r U_n$.

#prop([A prime and two primes],key:"eval-primes")[
  With $a_m=(m,1-m)$ the equation $ev_(a_m)=e_2$ cuts out $iota Spec(ZZ slash m ZZ)$ inside $XZ$. Write $V_m subset.eq Sq$ for equality of the two evaluations at $a_m$. For distinct primes $p,q$ one has
  $ Spec field_p boxtimes Spec field_q subset.eq V_m
   quad arrow.l.r.double quad p q divides m " or " p q divides (m-1). $
]

#proof[
  Within one mark equality of operations detects equality of tuples. The equation is thus $m=0$ already on presheaves, which proves the first assertion by finite-limit preservation. For the second assertion either divisibility condition gives the same selector in both factors. Conversely use #xr("mixed-test"). The two multiplicative submonoids meet only at zero and one. Equality of the first entries forces the same one of these two residues.
]

An equation between entries is weaker than an equation between operations, as #xr("cost-forget") shows. We exploit both possibilities. The entry equations define power correspondences. The loss incurred on passing to entries leads to an entropy theory.

#exercises()

#exercise([Line bundles])[
  Give a direct proof of #xr("product-pic") by writing transition matrices on rectangles. Use the fact that any finite collection of nonempty opens in each of the other factors has nonempty intersection.
]

#exercise([Closed points])[
  Determine the generizations of $(p,q)$ and its smallest closed neighborhood in the sense of closed subsets containing it. Compute the pullback of the open complement of that point under the diagonal, distinguishing $p=q$ from $p!=q$.
]

#exercise([Why irreducibility matters])[
  Let $X$ be the disjoint union of two copies of $XZ$. Construct a map from $X boxtimes XZ$ to $XZ$ which cannot be written as the projection to one factor followed by an ordinary map. Identify exactly where the proof of #xr("rigidity") uses irreducibility.
]

#exercise([All self-maps])[
  Describe the endomorphism monoid of the absolute product of $m$ copies of $XZ$, including the order of composition. Determine its group of units.
]
