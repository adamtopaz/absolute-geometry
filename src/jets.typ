#import "style.typ": *

= Arithmetic jets and contact <ch-jets>

#intro[An integer determines points at every finite precision. We will regard a congruence modulo $p^n$ as a point of a scheme in characteristic $p$, with distinct coordinates for the different digits. This permits two operations that are hard to see in the original congruence. One can vary the digits independently, and one can prescribe orders of contact at many translates simultaneously.]

== A functor on residue rings <sec-jets>

Fix $n>=1$ and write $S_n=Spec ZZ slash p^n ZZ$. Given a scheme $X$ over $S_n$, define
$ J_n (X)(R)=X(W_n (R)) quad (R "an" FF_p"-algebra"). $
For $X$ over $ZZ$ we implicitly base change to $S_n$. The indexing gives $J_1 (X)=X_(FF_p)$. Ordinary reduction will be denoted by $pi_1$.

#prop([Representability],key:"greenberg")[
  $J_n (X)$ is represented by an $FF_p$-scheme. This construction preserves fiber products and open immersions, and takes schemes of finite type to schemes of finite type.
]

#proof[
  On an affine presentation, replace each variable by a length $n$ Witt vector of indeterminates. For each defining polynomial impose the vanishing of all $n$ digits of its value. These are polynomial equations by #xr("witt-ring"). This presents the functor, also for infinite presentations. For a principal open one need only invert the first digit of the defining function.

  To justify gluing over a nonlocal $R$, the map $Spec R arrow.r Spec W_n (R)$ is a homeomorphism by nilpotence of $L^1$. Moreover
  $ W_n (R)[[f]^(-1)] iso W_n (R_f) $
  where $[f]$ denotes the Teichmüller lift and the left hand side denotes localization. Indeed multiplication by $[f]$ multiplies digit $i$ by $f^(p^i)$ by the identity for $V$ in #xr("sec-ghosts"). Clear the finitely many denominators, and apply the same calculation to elements vanishing after localization. Thus affine charts glue, with their intersections the inverse images of the corresponding opens under $pi_1$. The assertion on fiber products follows from the functor of points. A finite cover by finite type affines suffices in the last assertion.
]

For example $J_n (bb(A)^d)=bb(A)^(n d)$ as schemes over $FF_p$. Its additive group law is the Witt group law. At the next level this distinction affects even the equation of a line. If $X$ is $A+B=C$, then $J_2 (X)$ has equations
$ A_0+B_0=C_0, quad A_1+B_1-C_p (A_0,B_0)=C_1. $
Take $C$ equal to the integer $1$. A lift of a binary choice to this jet has $A_1+B_1=C_p (A_0,B_0)$. In particular the entropy is the exact obstruction to lifting the two entries by their multiplicative representatives while preserving their sum.

#thm([Smooth truncation],key:"smooth-jet")[
  Let $X$ be smooth over $S_(n+1)$ and $X_1$ its special fiber. The truncation
  $ J_(n+1) (X) arrow.r J_n (X) $
  is a torsor for the vector bundle $pi_1^* (F_(X_1)^n)^* T_(X_1 slash FF_p)$, where $F_(X_1)$ is absolute Frobenius. For an étale morphism $X arrow.r Y$ the square of these truncations is Cartesian.
]

#proof[
  The last digit of $W_(n+1) (R)$ is a square-zero ideal identified by $V^n$ with $R$ on which a Witt vector $a$ acts by $a_0^(p^n)$. On an affine chart two lifts of the same point differ by a derivation into this module. Conversely adding any such derivation gives another lift, since the product of two error terms vanishes. The derivations are exactly sections of the displayed pullback of the tangent bundle. Smoothness gives lifts locally, by the infinitesimal lifting property on smooth affine charts. These local descriptions respect restrictions by the localization argument above. In the relative étale case existence and uniqueness of a lift over a specified lift in $Y$ are the defining infinitesimal property.
]

#ex([A singular fiber])[
  Take $X=Spec ZZ[T] slash (T^2-p)$, $p$ odd. On fields the first digit of a point over $p$ must be zero. At length two its square then vanishes, while the integer $p$ has last digit one. No geometric point lifts to length two. In the smooth case a $d$-dimensional special fiber would instead have fibers of successive truncation isomorphic over a geometric point to affine $d$-space.
]

#source[This is the unramified Greenberg construction. For a more general treatment see #link("https://arxiv.org/abs/1311.0051")[Bertapelle and González-Avilés]. The use of Witt vector rings on all $FF_p$-algebras is important. Restricting to perfect fields alone would discard infinitesimal information about the jet scheme.]

== The weights of the digits <sec-jets-weight>

Work over a field $k$ of characteristic $p$. Write $X_i=(X_(i,0),dots,X_(i,n_i-1))$ for independent vectors of depths $n_i>=1$ indexed by a finite set $I$. Their polynomial ring will be denoted $P$. If $tau_i>=0$ prescribe the weight
$ mw_tau (X_(i,l))=tau_i p^(l+1-n_i). $
Extend by addition on products of variables. Denote the spaces spanned by monomials of weight at most $a$, exactly $a$, or strictly greater than $a$ by $P_(tau,<=a)$, $P_(tau,=a)$ and $P_(tau,>a)$. The last is an ideal for nonnegative $a$. The constant vector of ones gives the *ordinary jet weight*.

#prop([Homogeneity],key:"jet-homogeneous")[
  Use depth $n$ for every variable. The $j$-th digit of a sum of vectors is homogeneous of ordinary jet weight $p^(j+1-n)$. For a product of two independent vectors its weight is $p^(j+1-n)$ separately in each. If $f in ZZ[X_i:i in I]$ has ordinary polynomial degree at most $d$, digit $j$ of its Witt evaluation has ordinary jet weight at most $d p^(j+1-n)$.
]

#proof[
  Before normalization assign weight $p^l$ to digit $l$. Then ghost $j$ is homogeneous of weight $p^j$. Solve for digit $j$ of a sum by subtracting the already homogeneous terms of the earlier digits and dividing by $p^j$ over the integers. The same induction for multiplication uses the bidegree $(p^j,p^j)$. For the last assertion apply the result to each monomial and then use the addition polynomials. Constant Witt digits are scalars of weight zero.
]

The normalization makes the top digit have weight one. With this convention a polynomial on the original affine space has a second useful incarnation
$ f^sharp=overline(f)((X_(i,0)^(p^(n-1)))_i). $
Here $overline(f)$ denotes reduction modulo $p$. Thus $f^sharp$ is the first digit of the evaluation raised to the $p^(n-1)$-st power. Its monomials have precisely the original weights when the ordinary variables have weights $tau_i$. For an integer tuple $z$, let $j_n (z)$ denote the Witt digits of its image in $(ZZ slash p^n ZZ)^I$. Then
$ f^sharp (j_n (z))=f(z) mod p. $
In particular this operation preserves multiplication. The actual top digit of a product need not be the product of its top digits.

#ex([Two weights on one vector])[
  At depth three, the basic weights are $p^(-2),p^(-1),1$. The term $X_0^p Y_1$ has weight $2 slash p$ and $X_0^(p^2) Y_2$ has weight $2$. The polynomial $X_0^(p^2)$ alone has weight one. A condition on this weight gives the same bound for every $p$ on the degree of the polynomial being lifted.
]

== Translation and Taylor coefficients <sec-jets-Taylor>

Use independent variables $Y$ of the same depths as $X$. Define linear maps $D_alpha$ by the ordinary coefficient expansion
$ f(X+_W Y)=sum_alpha (D_alpha f)(X)Y^alpha, $
where the addition in each block is Witt addition. These are the Hasse derivatives for the chosen group law. We use multi-indices in the *digit* variables and write $mw_tau (alpha)$ for their monomial weights.

#lem([Contact calculus],key:"witt-contact")[
  The following assertions hold for any depths.
  + $D_0$ is the identity and $D_alpha (f g)=sum_(beta+gamma=alpha)(D_beta f)(D_gamma g)$.
  + Translations commute with every $D_alpha$.
  + $D_alpha$ sends $P_(tau,<=a)$ into $P_(tau,<=a-mw_tau (alpha))$.
  + At a point $y$ the condition $(D_alpha f)(y)=0$ for all $mw_tau (alpha)<=b$ is equivalent to $f(y+_W X) in P_(tau,>b)$.
]

#proof[
  The first claim follows by taking coefficients of products. The second uses associativity and commutativity of the group law, translating the first input. For the third, addition preserves each block weight separately by #xr("jet-homogeneous"), since both inputs of that block carry the same weight. Taking the coefficient in the second block of variables subtracts the indicated amount. The last claim is the definition applied to the Taylor expansion.
]

For instance at depth two in one variable,
$ D_((1,0)) X_1 = -X_0^(p-1), quad D_((0,1)) X_1=1. $
This records the variation of a carry under a displacement of the first digit. The ordinary coordinate derivative with respect to $X_0$ alone would give zero.

#prop([The order of contact is intrinsic to the filtration],key:"contact-order")[
  For nonzero $f$ let $nu_(tau,y) (f)$ be the least monomial weight occurring in $f(y+_W X)$, and put $nu_(tau,y) (0)=infinity$. This is a multiplicative valuation on $P$ in additive notation. For $tau_i>0$, its positive ideal at a rational point $y$ is the maximal ideal of $y$. With $tau=1$ and a common depth, a polynomial change of variables on the original affine space with polynomial inverse over $ZZ$ preserves this order at corresponding points of the jet spaces.
]

#proof[
  Least-weight parts multiply in the polynomial domain and sums can only increase the minimum. A polynomial has positive order for positive weights precisely when its constant term in the translated coordinates vanishes. To verify invariance, write the Witt evaluation of a polynomial $f$ at $y+_W X$ as $f(y)+_W Q(X)$ by expansion in the Witt ring. Each term of $Q$ contains at least one whole vector $X_i$. By the multiplicative bidegrees in #xr("jet-homogeneous"), each digit $j$ of every such term has minimum weight at least $p^(j+1-n)$. Addition preserves these bounds. Substituting all the $Q$ into a translated polynomial therefore cannot decrease its least weight. Apply the same argument to the inverse.
]

#source[In project 11, #text(font:"DejaVu Sans Mono",size:8pt)[M36453.lean], lines 11–96, defines the digit indices, normalized weights, polynomial subspaces, Witt evaluations, coefficients $D$ and translated order conditions. Its ambient Witt vectors have infinitely many coordinates. Every polynomial under discussion uses only the indicated initial digits, so the truncations here give the same evaluations.]

#problems[

#exercise([A line and a graph])[
  Write the two equations of the length-two jet of $Y=X^2+1$. Check the smooth truncation statement directly and identify the Frobenius twist of the differential in the last digit.
]

#exercise([Increasing depth])[
  Under the projection from depth $n+1$ to depth $n$, calculate the effect of pullback on ordinary jet weight. Compare the two operations $f |-> f^sharp$.
]

#exercise([A singular substitution])[
  For the map $X |-> X^e$ at the origin, show that at equal depth the order of any nonzero pulled-back monomial is multiplied by $e$ whenever its image is nonzero. Examine $e=p$ over $FF_p$.
]

#exercise([Nonlinear translation])[
  Determine $D_((i,0)) X_1$ for $1<=i<=p$ and compare with ordinary Hasse derivatives. Explain the need for a weighted order when equations at distinct Witt translates are combined.
]
]
