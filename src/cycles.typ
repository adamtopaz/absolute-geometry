#import "style.typ": *

= Power correspondences and Euler factors <ch-cycles>

#intro[The map $a |-> a^j$ respects multiplication. Its failure to respect addition keeps it from acting on arbitrary ordinary schemes. The absolute product provides a place to compare this map with an additive reading of the same functions. We will recover the Euler factors of an arithmetic scheme, then the local factors of a Galois representation, from actual intersections.]

== Comparing powers <sec-powers>

Let $X=Spec A$. In $X boxtimes X$ compare two points $x,y$. Each gives, for every $a in A$, an element of $Mcoef$ by #xr("line-ring"). Write it as $[x(a)]$, suppressing the mark. For positive integers $u,v$ impose the simultaneous equations
$ [x(a)]^u = [y(a)]^v quad (a in A). $
This makes sense on a chart by taking a small limit of equalizers. In particular it defines an affine subobject. We first check that these comparisons make sense on a general scheme.

#lem([Independence of chart],key:"change-powers")[
  Suppose $x,y$ locally land in a common affine open $U$ and satisfy the comparison there. They have the same inverse image of every open subset of $X$. On any other common affine neighborhood the same comparison holds.
]

#proof[
  Work first inside $U=Spec A$. For $a in A$ the inverse images of $D(a)$ agree. Indeed, a power in a commutative monoid is a unit if and only if the element is a unit, and #xr("line-ring") detects units in the ring of each mark. On that open, the comparison extends to $A[1 slash a]$ by division. Passing to unions proves equality of inverse images of opens.

  If the first point lies also in an affine open $V$, refine by principal opens $D(a)$ of $U$ inside $U sect V$. The second point lies in the same opens. Functions on $V$ restrict to functions in $A[1 slash a]$, for which the comparison holds. These local equalities descend.
]

#defn([Power correspondence],key:"power-cor")[
  For any scheme $X$, define $Gamma_j (X) subset.eq X boxtimes X$ by the comparison $(u,v)=(j,1)$, locally on common affine charts. It is an absolute scheme, covered by the affine equation spaces just constructed. We orient it from the first factor to the second.
]

The condition includes the existence locally of a common affine neighborhood. By the lemma the restriction to $U boxtimes U$ for any affine open is precisely its affine equation space. This proves the assertion about the atlas.

There is a useful single object on which all powers act. In the topos take the disjoint union of copies of $iota X$ indexed by positive integers. Identify $(x,u)$ with $(y,v)$ when the displayed comparison holds locally in common charts. This is an equivalence relation. For transitivity, use the common middle point and #xr("change-powers") to refine the two comparisons to one chart. Call the quotient $powX(X)$ and write $c_X (x)$ for the class of $(x,1)$.

#prop([Multiplicative action],key:"pow-action")[
  The assignment $X |-> powX(X)$ is functorial in ordinary schemes. It carries natural maps $Psi_j (x,u)=(x,j u)$ with $Psi_j Psi_k=Psi_(j k)$. Moreover
  $ Gamma_j (X) = braces((x,y): c_X (y)=Psi_j c_X (x)). $
  Thus the composite relation $Gamma_k circ Gamma_j$ is contained in $Gamma_(j k)$. If $X$ is over $FF_p$, then
  $ Gamma_(p^r)(X)=(iota Frb_X^r times Id)^(-1) Gamma_1 (X), $
  where $Frb_X$ is absolute Frobenius.
]

#proof[
  For a map $X arrow.r Y$ work locally where the images lie in an affine open of $Y$. Refine inside its inverse image by affine opens of $X$, using #xr("change-powers") for the other point. Pullback of regular functions gives the comparison in $Y$. Powers preserve the relation, and the displayed equality follows because quotients of equivalence relations are effective. The last statement follows from $[x(a)]^(p^r)=[x(a^(p^r))]$.
]

The relation $Gamma_1$ retains more pairs than the diagonal. The two graphs in #xr("real-test") agree on all entries by #xr("cost-forget"). Conversely a power comparison places strong constraints on the points. On opens it forces them to be indistinguishable. In particular an absolute prime pair of different characteristics cannot satisfy it.

== Intersections with the diagonal <sec-fixed>

For $j>=2$ let $F_j (X)$ be the ordinary subscheme with equations $a^j=a$ for all local functions. The ideal on an affine localizes to the corresponding ideal on a principal open, since the equation extends to inverses. For the rest of this section, $X$ is of finite type over $ZZ$.

#thm([The fixed scheme],key:"fixed")[
  There is an identity of subobjects of $iota X$
  $ Delta_X^(-1) Gamma_j (X)=iota F_j (X), $
  and the ordinary scheme on the right is described by
  $ F_j (X) iso ⨿_(x in X_"cl", Nrm x -1 divides j-1) Spec kappa(x), quad Nrm x = card kappa(x). $
  Here $X_"cl"$ denotes the closed points. The coproduct is finite, with each residue field occurring once per point.
]

#proof[
  On an affine chart both equations now use a single mark. Its coefficient map is injective in the sense of #xr("line-ring"). The equation says exactly that $a^j-a$ vanishes. The ideal generated by all these differences is generated by a finite subset because the coordinate ring is noetherian. Vanishing of that subset implies all the equations by ring operations within the mark. This finiteness lets us use preservation of finite limits by $iota$ without assuming it preserves arbitrary intersections. Gluing proves the first assertion.

  In the quotient ring every $b$ satisfies $b^(j^r)=b$ for all $r>=1$. Thus every nilpotent vanishes. Each prime quotient is a domain with at most $j$ elements, by the root bound for the polynomial $T^j-T$ in its fraction field. It is a field. A reduced noetherian zero-dimensional ring is a finite product of fields. The multiplicative group of a finite field is cyclic, so the allowed residue fields are exactly those in the formula. A finite affine covering proves finiteness globally. Such points are closed since a finite type $ZZ$-algebra is Jacobson and its closed residue fields are finite. Equivalently, a point with finite residue field is closed in every affine neighborhood of any of its specializations.
]

For a finite scheme $Y$ supported at finite primes set
$ ardeg Y=sum_(y in Y) "length"_(ox_(Y,y))(ox_(Y,y)) log card kappa(y). $
This is the logarithm of the order of its ring of global sections as an additive group. A composition series of each Artinian local factor proves the equality. The empty scheme has degree zero.

#ex([The integers],key:"integers-fixed")[
  On $XZ$ the intersection has coordinate ring
  $ ZZ slash (gcd_(n in ZZ) (n^j-n)) iso product_(p-1 divides j-1) FF_p. $
  For $j=7$ the primes are $2,3,7$, giving degree $log 42$. No prime is counted twice. At a prime in the list evaluating at $n=p$ already gives valuation one.
]

#ex([Counting points on a special fiber],key:"finite-points")[
  If $X$ is over $FF_p$ and $j=p^r$, then
  $ ardeg F_(p^r)(X) = card X(FF_(p^r)) log p. $
  A point of degree $f$ contributes when $p^f-1 divides p^r-1$, equivalently when $f divides r$. In that case it has $f$ embeddings into $FF_(p^r)$. On $bb(P)^1_(FF_p)$ this gives the degree $(p^r+1)log p$ including the point at infinity.
]
== Recovering the zeta function <sec-zeta-reconstruction>

Put $I_X (j)=ardeg F_j (X)$. For $m>=2$ let $b_X (m)$ be the number of closed points of norm $m$. By #xr("fixed") we have
$ I_X (d+1)=sum_(e divides d) b_X (e+1) log(e+1). $
The shift by one is the order of the multiplicative group of a finite field. It is essential here.

#thm([Zeta reconstruction],key:"zeta-reconstruction")[
  For every finite type $ZZ$-scheme $X$ the degrees $I_X (j)$ for $j>=2$ determine its zeta function. More precisely,
  $ b_X (m) log m = sum_(d divides m-1) mu((m-1) slash d) I_X (d+1), $
  and in a right half-plane
  $ -frac(zeta'_X (s),zeta_X (s)) =
    sum_(m>=2) b_X (m) log m sum_(r>=1) m^(-r s). $
]

#proof[
  The first formula is Möbius inversion. By definition $zeta_X (s)$ is the product of $(1-(Nrm x)^(-s))^(-1)$ over closed points. For some $n$ a finite affine covering embeds each of its members into affine $n$-space over $ZZ$. Thus $b_X (q)<=C q^n$ for prime powers $q$, and other values vanish. In $re s>n+1$ we may take the logarithm by its series and differentiate locally uniformly. This gives the second formula. The normalization $zeta_X (s) arrow.r 1$ on the positive real axis at infinity fixes the multiplicative constant.
]

For $X=XZ$ this procedure gives the Riemann zeta function. The recovery of a Dirichlet series is a first step. Its analytic continuation and the location of its zeros are further questions, addressed in #xr("ch-critical") for number fields. For the classical definition see #link("https://math.mit.edu/~poonen/papers/aws2014.pdf#page=4")[Poonen, §5].

== Intersections with Galois graphs <sec-twisted>

Let $L slash QQ$ be Galois with group $G$ of order $d$, let $X=Spec ox_L$, and write $X_p$ for the ordinary fiber at $p$. For $sigma in G$ use the scheme map $sigma^*$ induced contravariantly by the ring automorphism $sigma$. For $r>=1$ pull $Gamma_(p^r)(X)$ back along
$ iota X_p arrow.r X boxtimes X, quad x |-> (x,sigma^* x). $
Call the resulting ordinary intersection $Y_(sigma,p,r)$, suppressing $iota$, and set
$ D_(sigma,p,r)=ardeg Y_(sigma,p,r), quad
  nu_(p,r)(sigma)=D_(sigma,p,r)/(d log p). $

#lem([The local equation],key:"twisted-local")[
  The intersection is represented by the quotient of $ox_L slash p ox_L$ by the equations $sigma(a)=a^(p^r)$ for all $a in ox_L$. It is reduced, even at a ramified prime. For a prime $frak(P)$ of $L$ above $p$ write $G_frak(P)$ and $I_frak(P)$ for the decomposition and inertia subgroups, $f_frak(P)$ for the residue degree, and $phi_frak(P)$ for any lift of arithmetic Frobenius in $G_frak(P)$. Then
  $ D_(sigma,p,r) = (log p) sum_(frak(P)|p) f_frak(P)
    bold(1)_(sigma in phi_frak(P)^r I_frak(P)). $
]

#proof[
  Both evaluations now use one mark. As in #xr("fixed") the ordinary equations are enough, and only finitely many are needed. If $h$ is the order of $sigma$, iterating the equations for $a,sigma(a),dots$ gives $a=a^(p^(r h))$ in the quotient, so nilpotents vanish. A prime above $p$ survives precisely when $sigma(a) equiv a^(p^r) mod frak(P)$ for all $a$. Taking kernels first shows that $sigma$ preserves $frak(P)$. The residue action is then exactly the specified Frobenius power, giving the coset condition. Each surviving residue field contributes $f_frak(P)log p$.
]

We recall the local Galois facts being used. The primes above $p$ form one orbit. If $g$ is their number, $e=abs(I_frak(P))$ the ramification index and $f=f_frak(P)$, then $d=g e f$. The map to the residue Galois group identifies $G_frak(P) slash I_frak(P)$ with the cyclic group of order $f$ generated by arithmetic Frobenius. Thus $nu_(p,r)$ has total mass one. It is the law obtained by choosing a prime over $p$ uniformly and then choosing a uniform lift of the indicated residue automorphism at that prime.

#cor([The weights in the prime estimate],key:"prime-weights")[
  With the discriminant denoted by $D_L$, the weights in #xr("sec-weights") satisfy
  $ w_sigma (p) log p =
     bold(1)_(p divides.not D_L) D_(sigma,p,1)/d. $
  For any number field $K$ the number $a_K (p)$ of prime ideals of norm $p$ satisfies
  $ a_K (p) log p = ardeg F_p ((Spec ox_K)_p). $
]

#proof[
  Off the discriminant $e=1$, so the coset is a singleton and $f slash d=1 slash g$. The convention of the arithmetic source assigns zero weight at ramified primes. The second assertion counts the residue fields of degree one using #xr("finite-points").
]

The finite prime estimate in #xr("finite-zeta") now has a literal intersection interpretation. For $Z=(q m^2)^2$ and $Y=rho m^2$, multiplying by $d$ gives
$ sum_(p<=Z, p divides.not D_L) D_(sigma,p,1)
  (H(m^2 slash p)/m^2-H(Y slash p)/Y)
  <= 4 log q+d C_(L,B) (log m)^N/m. $
In this display $H$ is the kernel defined there. This is the precise step at which a numerical bound on weighted intersections is required. The formal geometry identifies what is being bounded.

== All finite Artin factors <sec-artin>

Let $rho:G arrow.r GL(V)$ be a finite-dimensional complex representation, with character $chi$. For each $p$ fix a prime above it and abbreviate its inertia group by $I$ and its Frobenius lift by $phi$. Use the arithmetic-Frobenius convention for the local factor
$ L_p (s,rho)=det(1-p^(-s) rho(phi) | V^I)^(-1). $
Choice of a different lift acts identically on the invariant subspace, and changing the prime conjugates the data.

#thm([The inertia average],key:"inertia")[
  For every $p$ and $r>=1$,
  $ sum_(sigma in G) chi(sigma) nu_(p,r)(sigma) =
    tr(rho(phi)^r | V^I). $
  Consequently, for $re s > 1$ the Euler product over the finite places, written $L(s,rho)=product_p L_p (s,rho)$, satisfies
  $ -frac(L'(s,rho),L(s,rho)) =
    1/d sum_p sum_(r>=1) p^(-r s)
    sum_(sigma in G) chi(sigma) D_(sigma,p,r). $
]

#proof[
  By #xr("twisted-local"), every prime above $p$ contributes the same average, since $chi$ is a class function. This average is
  $ 1/abs(I) sum_(tau in I) tr(rho(phi)^r rho(tau))
    = tr(rho(phi)^r e_I), quad
    e_I=1/abs(I) sum_(tau in I) rho(tau). $
  The operator $e_I$ is the projection to $V^I$ and commutes with $rho(phi)$ because $phi$ normalizes $I$. This proves the first assertion. Expand the logarithm of the local determinant using the eigenvalues, which are roots of unity. The series and its derivative converge locally absolutely on the indicated half-plane, giving the second assertion.
]

#ex([The Gaussian integers],key:"gaussian-integers")[
  Take $L=QQ(i)$, $G=braces(1,c)$ with $c$ complex conjugation. At an odd prime, $T^2+1$ splits if and only if $p equiv 1 mod 4$. The law $nu_(p,1)$ is then concentrated at $1$, and at $c$ for $p equiv 3 mod 4$. At $p=2$ there is one ramified prime of residue degree one. Both graphs give degree $log 2$, so the law is uniform on $G$. Pairing with the sign character gives zero at $2$ and $1,-1$ in the two odd cases. The sign representation has no inertia invariants at $2$, exactly as the calculation predicts.
]

The argument reconstructs local factors, including those at bad primes. It does not establish holomorphy of a general Artin $L$-function. When $rho$ is a permutation action the local factors themselves are zeta factors of the associated finite étale $QQ$-algebra. The following proof includes ramification.

#prop([Permutation actions],key:"perm-artin")[
  Let $K=L^J$ for a subgroup $J$ of $G$. For $V=CC[G slash J]$ the Euler product in #xr("inertia") is $zeta_K (s)$ on $re s>1$.
]

#proof[
  The sums of basis vectors over $I$-orbits form a basis of $V^I$. The action of $phi$ permutes this basis. Its cycles correspond to $G_frak(P)$-orbits on $G slash J$, hence to primes $frak(p)$ of $K$ over $p$. For a coset with stabilizer $J'$ the length of the cycle of its $I$-orbit is
  $ [G_frak(P) : I (G_frak(P) sect J')]=f(frak(p) slash p). $
  Indeed the image of $G_frak(P) sect J'$ in the residue Galois group has order equal to the relative residue degree for $L$ over the corresponding conjugate of $K$. Use the tower law. A cycle of length $f$ contributes $1-T^f$ to the characteristic determinant $det(1-T rho(phi))$ on invariants. This gives the local Dedekind factors.
]
== When both readings move <sec-two-powers>

The first intersection #xr("fixed") has no multiplicities. To see a thickening, compare $Psi_i c_X$ and $Psi_j c_X$ on the same ordinary point, with $1<=i<j$. On $XZ$ the answer is
$ iota Spec(ZZ slash d_(i,j)), quad d_(i,j)=gcd_(a in ZZ)(a^j-a^i). $
Again a finitely generated ideal suffices. The following formula displays the entire local thickness.

#prop([Integral powers],key:"thickness")[
  Put $h=j-i$. For odd primes $p$ let $b_p (h)=0$ if $p-1$ does not divide $h$, and $b_p (h)=1+v_p (h)$ otherwise. Put $b_2 (h)=1$ for odd $h$ and $b_2 (h)=2+v_2 (h)$ for even $h$. Then
  $ v_p (d_(i,j)) = min(i,b_p (h)). $
]

#proof[
  Among multiples of $p$ the minimum valuation of $a^i (a^h-1)$ is $i$, attained at $a=p$. For a unit and odd $p$ with $p-1$ not dividing $h$, choose a generator modulo $p$. Otherwise $a^(p-1) equiv 1 mod p$, and raising a number of the form $1+p^k u$ with $p$ not dividing $u$ and $k>=1$ to the $p$-th power raises the valuation of the difference from one by exactly one. Raising to an exponent prime to $p$ preserves it. Both statements follow by binomial expansion. Thus every unit contributes at least $1+v_p (h)$, and $a=1+p$ attains it.

  For $p=2$ every odd $a$ has $a^2 equiv 1 mod 8$ and $a=3$ attains valuation three for $a^2-1$. Each further squaring adds one since $u+1$ has valuation one when $u equiv 1 mod 4$. Odd powers preserve the valuation. When $h$ is odd the test $a=3$ already gives the minimum one.
]

#ex([A nonreduced intersection])[
  For $i=4$ and $j=10$, the primes are $2,3,7$ as in #xr("integers-fixed"), now with multiplicities $3,2,1$. The logarithmic degree is $3 log 2+2 log 3+log 7$. Its reduced support is unchanged. This is the first example in which the powers retain higher congruence information.
]

#problems[

#exercise([Inversion])[
  From the degrees at $j=2,3,4,7$ compute the contributions at norms $2,3,4,7$ for $X=XZ$. Repeat with $X=Spec ZZ[i]$. Account separately for the prime above $2$.
]

#exercise([A twisted count])[
  Let $X$ be affine of finite type over $FF_p$ and let $sigma$ be an automorphism of finite order. Show that the intersection of its graph with $Gamma_(p^r)$ has degree $log p$ times the number of geometric points where the automorphism agrees with the $r$-th absolute Frobenius acting on coordinates.
]

#exercise([A quadratic factor])[
  Deduce the Euler product identity $zeta_(QQ(i))(s)=zeta(s)L(s,chi_4)$ from #xr("gaussian-integers"), checking the powers of Frobenius as well as the primes. Here $chi_4$ is the nontrivial character modulo four extended by zero on even integers.
]

#exercise([The support of the comparison])[
  Show that $Gamma_1 (XZ)$ is strictly larger than the diagonal although $r(Gamma_1 (XZ))=XZ$. For $j>=2$ show that $r(Gamma_j (XZ))$ is the reduced finite scheme of #xr("integers-fixed"). Why does this computation on ordinary schemes alone fail to detect #xr("power-test")?
]
]
