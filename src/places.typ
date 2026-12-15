#import "style.typ": *

= Real and non-Archimedean places <ch-places>

#intro[In an absolute product one expects to be able to put the first factor at the real place and the second at a finite prime. We now construct such points and give them a topology. On ordinary schemes the construction recovers the underlying spaces of the usual analytic fibers. It also makes visible the interpolation between places through the trivial absolute value.]

== Valued tests <sec-valued>

A multiplicative seminorm on a ring $A$ is a map $v:A arrow.r Rinf$ preserving zero, one and multiplication, and satisfying $v(a+b)<=v(a)+v(b)$. Its kernel is prime. It determines an absolute value on the fraction field of the quotient by its kernel, and conversely. Trivial absolute values are allowed. Write $Val(A)$ for the space of these seminorms with the topology of pointwise convergence.

#defn([Valued realization],key:"valued")[
  A valued test is a test $T$ with nonzero local marked rings and a monoid map $v:M(T) arrow.r Rinf$ whose restriction to each mark is a multiplicative seminorm with kernel the maximal ideal of that mark. Morphisms commute with the readings $v$. For an absolute space $E$ put
  $ An(E)=colim_((T,v)) E(AS(T)). $
  A representative consists of a point on a test and the readings on that test.
]

The condition on kernels makes every ring map between corresponding marks local. As in #xr("measurement") it ensures that the closed point of a local ring carries the information relevant to localization.

#lem([Topology],key:"valued-topology")[
  For an open subspace $U$ of $E$, $An(U)$ is a subset of $An(E)$. A regular function $f:U arrow.r bb(A)$ has a well-defined absolute value on $An(U)$. There is a functor to topological spaces obtained by declaring all these subsets open and taking the coarsest such topology making all these values continuous. It preserves open immersions.
]

#proof[
  Membership in $U$ is preserved under arrows of valued tests. It is also reflected. Indeed pull the open back to $AS(T)$ for the source test. If the image point belongs, the arrow from the target test lies in one basic open of that union by #xr("subcanonical"). A principal restriction tests a unit in a specific marked ring by #xr("local-point"). A local ring map reflects units, so the first restriction is the entire source chart. Repeat for each successive restriction. Thus a zigzag witnessing equality of two points of $U$ in the colimit stays inside $U$.

  The absolute value of $f$ is obtained by applying $v$ to its entry in the chosen mark. The definition of a morphism makes the value independent of presentation. Pullback of an open is open, and a represented point belongs to the preimage exactly when its image belongs. Pullback also preserves the indicated functions. These facts give continuity of every induced map. The topology on an open agrees with the subspace topology because its opens are open in the ambient space and regular functions on those opens are already included.
]

#thm([Independent places],key:"analytic-product")[
  For an ordinary scheme $X$ the points of $An(iota X)$ are pairs consisting of $x in X$ and an absolute value on $kappa(x)$. On $Spec A$ this is $Val(A)$ as a topological space. More generally there is a natural homeomorphism
  $ An(X_1 boxtimes dots boxtimes X_m) iso product_i An(iota X_i) $
  for finitely many ordinary schemes, with $boxtimes$ denoting the product of their images over $Abs$.
]

#proof[
  By #xr("local-point") a representative on a valued test specifies, for each $i$, a mark $s_i$ and a map $Spec R_(s_i) arrow.r X_i$. The image of the closed point is $x_i$. Its residue field $kappa(x_i)$ embeds into that of the mark, so it inherits an absolute value. This tuple is unchanged along test morphisms.

  Conversely take the coproduct of the $P_(ox_(X_i,x_i))$. Each local ring has the induced seminorm via reduction at $x_i$. The coproduct description of $M$ gives a single reading by multiplication of the values in the different factors. The canonical local maps into $X_i$ give a point on this test. For any presentation of the same tuple, the corresponding local ring maps give a unique arrow from this coproduct preserving the selected data. This proves the bijections.

  For one affine the topology is precisely pointwise convergence. The principal open of $a$ is given by $v(a)>0$, and a regular function on an open is locally a fraction. Conversely the entries of $A$ themselves give all the evaluation functions.

  For products of integral affines, #xr("rect-coordinates") and #xr("basic-rect") show that all defining opens and functions are locally pulled back from individual factors, which proves the product topology. Here is the minor modification for arbitrary affine rings. The refinement argument of #xr("rect-descent") applies with nonzero rings in place of domains, omitting any empty localizations. At the first stage a map from a product chart to $ze bb(A)^1_ZZ$ is therefore represented on a covering by rectangles by single-mark ring elements. At the second stage this same calculation applies to morphisms between these charts by subcanonicity. A principal restriction is consequently a union of principal rectangles. Iteration gives the assertion for all opens, and local regular functions on them are locally single-factor functions on smaller rectangles. The projections supply the reverse inclusion of topologies. Cover arbitrary schemes by affines to finish.
]

#remark[This is a realization by topological spaces. On ordinary analytic fibers one can use their usual analytic structure sheaves. We will compute local analytic algebras in examples. The colimit in #xr("valued") by itself supplies no sheaf of analytic functions on every absolute space.]

== The spectrum of the integers <sec-star>

#thm([The branches over the integers],key:"ostrowski")[
  Besides the trivial absolute value on $QQ$, $An(XZ)$ has the following points.
  + The Archimedean branch $abs(n)_infinity^t$ for $0<t<=1$.
  + For every prime $p$, the branch $abs(n)_p^t=p^(-t v_p (n))$ on nonzero integers for $0<t<infinity$.
  + Its endpoint at $t=infinity$, zero on multiples of $p$ and one on other integers.

  All branches tend to the trivial point as $t$ decreases to zero. Every neighborhood of that point contains the whole of all but finitely many prime branches. The space is compact Hausdorff.
]

#proof[
  A nonzero kernel gives a finite residue field, hence its trivial absolute value. Otherwise we have an absolute value $v$ on $QQ$. If $v(n)<=1$ for integers, the binomial theorem applied to $(x+y)^m$ gives
  $ v(x+y)^m <= (m+1) max(v(x),v(y))^m. $
  Taking roots and passing to the limit proves the ultrametric inequality. The integers of value less than one then form a prime ideal. Unless the valuation is trivial this ideal is $(p)$ and the value on $p$ determines all the rest.

  Otherwise some $n>1$ satisfies $v(n)>1$. Express $n^k$ in base $m>=2$. There are at most $1+k log n slash log m$ digits and each digit has value at most $m$. The triangle inequality, followed by $k$-th roots and passage to the limit, gives
  $ v(n)<=max(1,v(m))^(log n slash log m). $
  Thus $v(m)>1$ for all $m>1$. Interchanging the bases gives proportional logarithms, and $v(n)<=n$ forces $t<=1$.

  Finally the defining equations and inequalities of seminorms describe a closed subset of $product_(n in ZZ)[0,abs(n)_infinity]$. This proves compactness and the Hausdorff property. The description of neighborhoods follows because only finitely many integer values are constrained at a time and a nonzero integer has finitely many prime factors.
]
#let star-figure = block(width:100%,above:10pt,below:9pt,breakable:false)[
  #let node(x,y,fill:green)=place(top+left,dx:x*1pt - 2pt,dy:y*1pt - 2pt,circle(radius:2pt,fill:fill))
  #let txt(x,y,b)=place(top+left,dx:x*1pt,dy:y*1pt,text(font:display,size:9.5pt,fill:ink,b))
  #let edge(x,y,clr)=place(top+left,line(start:(205pt,64pt),end:(x*1pt,y*1pt),stroke:0.83pt+clr))
  #box(width:100%,height:132pt)[
    #for (x,y,l) in ((91,9,2),(91,45,3),(91,83,5),(91,119,7)){
      edge(x,y,green)
      node(x,y)
      node(148,(64+y)/2,fill:ink)
      txt(4,y - 4,[$#l$-adic])
      txt(52,y - 4,[$FF_#l$])

    }
    #edge(321,64,warm)
    #node(321,64,fill:warm)
    #node(205,64,fill:ink)
    #txt(195,75,[trivial on $QQ$])
    #txt(225,47,[Archimedean])
    #txt(303,73,[$t=1$])
    #txt(88,128,[$dots$])
  ]
  #v(4pt)
  #set text(font:display,fill:gray,size:9.6pt)
  #emph[The space of seminorms on the integers.] Four of the countably many finite branches are shown. The interior dots on the left indicate the usual $p$-adic normalizations. A residue endpoint and the corresponding normalized place have different kernels.
]
#star-figure

#prop([Image of a power correspondence],key:"realized-powers")[
  For odd $j>=1$ the image of $An(Gamma_j (XZ))$ in $An(XZ)^2$ consists of the pairs $(v,v^j)$ for which $v^j$ is a seminorm. On the Archimedean branch this requires $t<=1 slash j$. For even $j>=2$ the image consists of the pair of residue endpoints at $2$.
]

#proof[
  The entry equations give the relation between seminorms. For $j=1$ the diagonal suffices. For odd $j>1$ take $A=QQ$ if the kernel is zero and $A=ZZ_((p))$ at a residue endpoint. In $Wop(A^bullet)$ put the ordinary mark and its entrywise $j$-th power. They embed and reflect units, and their integer interpretations differ. Read this test by the raw entries followed by $v$. Both marks have the required maximal kernel, and the hypothesized seminorm condition gives the triangle inequality on the second mark.

  One more check is essential. Equality under a particular raw reading need not imply equality in the universal coefficient monoid. For odd $j$ the second mark applied to $(a,-a,1)$ is literally the first applied to $(a^j,-a^j,1)$. Comparing their first entries in $M(T)$ gives the required equation there, for every $a in A$.

  For even $j$, the second entry assigned to $-1$ must equal one because the first has square one. The second ring has characteristic two, and the $j$-th power of $2$ in the first ring vanishes. The only resulting seminorm is the endpoint at $2$, realized by the ordinary point over $FF_2$.
]
== Fibers of the space of seminorms <sec-analytic-fibers>

Let $X$ be of finite type over $ZZ$. There is a continuous map
$ An(iota X) arrow.r An(XZ). $
We identify its fibers at the standard places, including their topologies. An observation about the Archimedean case will be useful.

#lem([Complete Archimedean fields],key:"arch-fields")[
  A complete valued field extending $RR$ with its usual absolute value is isometrically isomorphic over $RR$ to $RR$ or $CC$.
]

#proof[
  Let $E$ be the field. Its complexification $E tensor_RR CC$ is a complex unital Banach algebra. For instance use the completed projective tensor norm, which is equivalent to the product norm on the two copies of $E$ and is submultiplicative. Each $x in E$ has nonempty complex spectrum there. Indeed if $(z-x)^(-1)$ existed for every $z$, the resolvent would be entire by the local geometric series and tend to zero at infinity. Applying continuous linear functionals and Liouville's theorem would make it zero.

  For a spectral value $z=a+i b$, the element $(x-a)^2+b^2$ of $E$ must vanish, since otherwise it would be invertible and so would both its commuting factors in the complexification. Thus either $x$ is real or a square root of $-1$ lies in $E$. In the latter case the same quadratic argument puts every element in that copy of $CC$. On its ordinary unit circle the absolute value is bounded by two using real and imaginary parts. Applying the bound to all positive and negative powers shows that the value there is one.
]

#thm([The usual analytic fibers],key:"fibers")[
  Over the Archimedean point with $t=1$ the fiber is $X(CC)$ modulo complex conjugation. Over the $p$-adic point with $t=1$ it is the underlying Berkovich space of $X_(QQ_p)$. Over the endpoint at $p$ it is the corresponding space of $X_(FF_p)$ for the trivial absolute value. Over the common center it is the space of $X_QQ$ with $QQ$ trivially valued.
]

#proof[
  Work first with an affine $X=Spec A$. Over the usual Archimedean point, complete the residue field of a seminorm. It contains $RR$, so #xr("arch-fields") gives evaluation in $CC$, unique up to complex conjugation. Conversely a complex point defines the seminorm. For the topology choose finitely many affine coordinates. Bounding their absolute values by $R$ gives a compact closed subset of a polydisc modulo conjugation, mapping continuously and bijectively to the corresponding subset of a Hausdorff space. Its inverse is therefore continuous there. The interiors of such bounded regions cover.

  If the restriction to $ZZ$ is non-Archimedean, the binomial argument in #xr("ostrowski") makes the seminorm ultrametric on all of $A$. At the usual $p$-adic place its completed residue field contains $QQ_p$. The evaluation extends uniquely from $A$ to $A tensor_ZZ QQ_p$ in this completion. Conversely such a seminorm extending the standard value on $QQ_p$ is determined by restriction. Indeed the rational coefficient polynomials are dense on each bounded set of the affine coordinates for the uniform seminorm on values. More explicitly, for a polynomial of degree at most $n$ whose coefficients change by at most $epsilon$, values on $abs(x_i)<=R$ change in norm by at most $epsilon max(1,R)^n$. This proves both uniqueness and continuity of evaluation of every $QQ_p$-polynomial in the original topology. This is the seminorm definition of the Berkovich analytification on an affine chart.

  At the endpoint, passage to $A slash p A$ imposes exactly the residual condition. At the center, inverting nonzero integers extends the trivial absolute value on $QQ$ uniquely. Principal opens have the topology of nonvanishing loci in every case, so the affine descriptions glue.
]

For the nontrivial branches, raising a seminorm to a positive power transports a normalized fiber to the corresponding fiber of exponent $t$. In the Archimedean case the reverse operation requires justification. If $v$ restricts to $abs(·)_infinity^t$ then for elements $a,b$ the binomial estimate gives
$ v(a+b)^n <= (n+1)(v(a)^(1 slash t)+v(b)^(1 slash t))^(n t), $
because each term is bounded by the $t$-th power of the full ordinary binomial sum. Taking roots gives the triangle inequality for $v^(1 slash t)$.

#source[For the analytic line over the integers see #link("https://arxiv.org/abs/0809.2880")[Poineau, _La droite de Berkovich sur $ZZ$_], and for local analytic structures #link("https://arxiv.org/abs/1202.0799")[Poineau, _Espaces de Berkovich sur $ZZ$_]. The independent product in #xr("analytic-product") uses the marked tests of this book.]

== A unit disc and an annulus <sec-annulus>

On the $p$-adic fiber of the ordinary affine line with coordinate $T$, the locus $abs(T)<=1$ has its natural algebra of convergent series
$ QQ_p ⟨T⟩ =
   braces(sum_(n>=0) a_n T^n : a_n in QQ_p, a_n arrow.r 0). $
This is the completion of the polynomials for the maximum coefficient norm. Each seminorm of the indicated locus is bounded by this norm and extends uniquely to the completion. Conversely every bounded multiplicative seminorm of this algebra extending the given absolute value restricts to such a point. Thus the closed disc is the Berkovich spectrum of the Tate algebra. The analogous complex closed disc uses the usual local holomorphic functions. Uniform convergence on the closed disc has a different completion from the $p$-adic one.

Take the model $X=Spec(ZZ[T,U] slash (T U-p^n))$, with $n>0$. Over the standard $p$-adic place impose $abs(T),abs(U)<=1$. The resulting affinoid has algebra $QQ_p ⟨T,U⟩ slash (T U-p^n)$, and
$ p^(-n)<=abs(T)<=1, quad abs(U)=p^(-n) slash abs(T). $
For $p^(-n)<=r<=1$ there is a canonical seminorm
$ abs(sum_(j in ZZ) a_j T^j)_r = max_j abs(a_j)_p r^j $
on Laurent polynomials. Its multiplicativity follows by choosing in each factor the largest exponent attaining the maximum. In the coefficient at their sum there is exactly one summand of maximal weighted size. The ultrametric inequality gives equality of the product norm with the product of the norms.

#prop([Length of the annulus],key:"annulus")[
  The map $x |-> -log abs(T(x))$ onto $[0,n log p]$ has a continuous section given by the seminorms of radii $r=e^(-s)$. In the logarithmic length coordinate the resulting interval has length
  $ n log p = H(U_(p^n)) = ardeg Spec(ZZ slash p^n). $
]

#proof[
  The radii of the section have the prescribed values by the formula for $T$. Continuity follows from the maximum of finitely many continuous functions for each Laurent polynomial. The composite in the opposite order is a retraction onto the interval of these seminorms. The two remaining identities are #xr("lengths") and #xr("padding").
]

On the complex fiber of the same model the region $abs(T),abs(U)>=1$ is the annulus $1<=abs(T)<=p^n$. Its width in the coordinate $log abs(T)$ is again $n log p$. The two choices of inequalities correspond to the opposite signs of $log abs(p)$ at these places. The non-Archimedean interval has canonical Gauss points. At a fixed complex radius there is generally a full circle of points before conjugation. See #link("https://arxiv.org/abs/1404.0279")[Baker, Payne and Rabinoff] for the general theory of skeleta of non-Archimedean curves.

#exercises()

#exercise([The closed fiber inside the disc])[
  A point of the closed $p$-adic unit disc gives a map $ZZ_p [T] arrow.r ox_E$, where $E$ is its completed residue field. Determine the prime of $FF_p [T]$ obtained by reduction of the Gauss seminorms $r=1$ and $0<r<1$.
]

#exercise([A mixed pair])[
  Give a valued test presenting a point of $An(Sq)$ over the normalized Archimedean and $3$-adic places. Show that it cannot lie in any $Gamma_j$. Compare with the two copies of the normalized $3$-adic place.
]

#exercise([The central fiber])[
  On $QQ[T]$ with trivially valued coefficients, write down a nontrivial multiplicative norm with $abs(T)<1$. Find its kernel and explain why a point above the trivial central point need not itself have trivial absolute value.
]
