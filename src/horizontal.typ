#import "style.typ": *

= The logarithmic second fundamental form <ch-horizontal>

#intro[The trivial bundle has a connection. A modification at the marked points changes its regularity, and the slope filtration need not be horizontal. The part of the connection crossing the filtration is a version of the Kodaira–Spencer map. We determine how far it can cross. A calculation with divided derivatives gives the statement in all jet orders and in every characteristic.]

== The connection of a modification <sec-log-connection>

Let $D=P_1+dots+P_k$ be the reduced divisor of marks on $C=bb(P)^1_K$, $k>=2$, and put $d=k-2$. We first work with the bundle $E$ for finite integral weights. Write $E_(>=s)$ for the slope subbundle $E^[e(s)]$ of #xr("generated-bundle"). The bundle of logarithmic differentials is
$ Omega^1_C (log D)=Omega^1_C (D) iso cal(O)_C (d). $
Indeed in coordinate $t$ the differential $dif t$ has a double pole at infinity and no other zeros or poles.

#prop([Logarithmic connection],key:"log-connection")[
  Differentiation on the constant meromorphic space induces a connection
  $ nabla:E arrow.r E otimes Omega^1_C (log D). $
  At a mark of parameter $u$ its residue on the piece of weight $i$ is multiplication by $-i$ in $K$.
]

#proof[
  Use the local expression in #xr("bundle-sandwich"). For a constant $v$ in the piece of weight $i$ and a regular scalar function $a$,
  $ nabla(u^(-i) a v)=u^(-i) v otimes (dif a-i a (dif u)/u). $
  This has the required logarithmic order. Taking the coefficient of $dif u slash u$ on the fiber gives the residue. Away from $D$ the connection is the ordinary differential in the given trivialization.
]

The composite
$ theta_s:E_(>=s) arrow.r^nabla E otimes Omega^1_C (log D)
    arrow.r (E slash E_(>=s)) otimes Omega^1_C (log D) $
is $cal(O)_C$-linear, since the Leibniz term lies in the subbundle being divided out. This is the second fundamental form of the slope subbundle. It records the derivative of the corresponding moving subspace on the unmarked open.

#thm([The first slope bound],key:"first-slope-bound")[
  One has
  $ nabla E_(>=s) subset.eq E_(>=s-d) otimes Omega^1_C (log D). $
  Thus the second fundamental form takes values in grades from $s-d$ up to but excluding $s$.
]

#proof[
  Compose with the quotient by $E_(>=s-d)$. As $d>=0$, this is still a linear map of bundles. By #xr("bundle-splitting") every source line has degree at least $s$ and every target line has degree strictly less than $s-d+d=s$. A map between such lines is zero, since a line bundle of negative degree has no global sections. This applies componentwise in arbitrary rank.
]

For $d=0$ all the subbundles are horizontal. For $d>0$ the part crossing a full $d$ degrees induces a linear map
$ Gr^i E arrow.r Gr^(i-d) E otimes Omega^1_C (log D), $
where the graded pieces use successive integer steps. Terms from the next higher step land one step higher by the same theorem. This is the precise slope version of the variation map in #xr("sec-log-KS"). Here its source is a graded piece of a modification. In #xr("ch-kodaira") the source arose from an extension defined by the entropy class.

#ex([Maximal variation for three lines],key:"moving-KS")[
  In #xr("sec-third-lines") with $c=1$ the bundle has splitting $cal(O)(2) ⊕ cal(O)(1)$. The second fundamental form of its degree-two line is a map
  $ cal(O)(2) arrow.r cal(O)(1) otimes Omega^1_C (log D) iso cal(O)(2). $
  On the ordinary open the line is given by a projectivity, whose derivative is nonzero even in positive characteristic. In an affine frame $(1,f(t))$ the projection of its derivative to the quotient has coordinate $f'(t)$. For a fractional linear function this is a nonzero determinant divided by the square of the denominator. The map is therefore a nonzero endomorphism of a line bundle of degree two, hence an isomorphism. The loss of $k-2$ is attained.
]

== Logarithmic divided derivatives <sec-hasse-slope>

Iteration of the first derivative alone cannot recover every Taylor coefficient in characteristic $p$. To retain the coefficient of order $j$ use
$ partial^[j] s(t)=[h^j]s(t+h), quad
   partial^[j] t^i=binom(i,j)t^(i-j), $
with the value zero for $i<j$. The coefficients are interpreted in $K$. These operators are also called Hasse derivatives.

By a change of projective coordinate place one mark at infinity. For the other marks $a_1,...,a_(k-1)$ put
$ f(t)=product_(v=1)^(k-1) (t-a_v), quad
    D_j s=f(t)^j partial^[j] s. $
The polynomial $f$ has degree $d+1$. Although these formulas use a coordinate, the following statement controls jets in every parameter given by a projective coordinate.

#lem([Orders at all marks],key:"hasse-orders")[
  For each $e,j>=0$ the operator $D_j$ sends $A_e$ to $A_(e+j d)$ in numerator coordinates.
]

#proof[
  A polynomial of degree less than $e$ is taken to one of degree less than $e+j d$. At $a_v$ expand in powers of $t-a_v$. The term of order $i$ contributes only in orders at least $i$, since differentiation lowers the order by at most $j$ and $f^j$ restores $j$. The coefficient conditions increase with the order, so they are preserved.

  At infinity a term $t^i$ in the original polynomial has local order $e-1-i$ in its frame. It contributes only terms of degree at most $i+j d$. In the new frame their orders are at least $e+j d-1-(i+j d)=e-1-i$. Again the coefficient conditions are preserved. These calculations include zero coefficients and also hold when some binomial coefficients vanish in $K$.
]

#thm([Higher transversality],key:"hasse-slope")[
  At any ordinary $P$ the saturated slope filtration satisfies
  $ J_(P,n)(H_E (s)) subset.eq
       ⨁_(j=0)^(n-1) hat(Y)_P (s-j d) $
  for every $s in RR$ and $n>=1$.
]

#proof[
  In the coordinate just chosen the point $P$ is finite and $f(P)!=0$. For $e=e(s)>0$ the $j$-th Taylor coefficient at $P$ of an element of $A_e$ is $f(P)^(-j)$ times the value at $P$ of an element of $A_(e+j d)$. Since $e(s-j d)=e(s)+j d$, the coefficient belongs to the indicated cut of $hat(Y)_P$. For $e=0$ there is nothing to show.

  Near $P$ the slope subspace in the trivial bundle is generated by these sections in a local frame, by #xr("canonical-HN") and #xr("sat-sheaf"). A regular scalar multiplier can only mix earlier coefficients into later ones. These operations preserve the required inclusions, since the permitted spaces increase with $j$. The same triangular argument applies to any change of parameter at $P$.
]

#rem([The first missing derivative])[
  Over a field of characteristic $p$, the function $t^p$ has zero first derivative everywhere. Its $p$-th divided derivative is one. This is why the uniform estimate in all orders is a separate assertion from the existence of a connection with the stated slope bound.
]

== Measuring the change of a subspace <sec-slope-contact>

One can already read a bound on contact from #xr("hasse-slope"). Suppose a section in the cut at $s$ has zero value at $P$ and all lower coefficients up to order $j-1$ vanish. Division by the $j$-th power of a local parameter stays in the same saturated subbundle. Its first nonzero coefficient therefore belongs to $hat(Y)_P (s)$, a sharper statement than mere membership in $hat(Y)_P (s-j d)$. The two statements concern different operations. The slope drop controls the later coefficients even in the presence of a nonzero earlier term.

#source[The divided derivatives and the order estimates correspond to project 11, #raw("M90125.w715349"), #raw("w253562"), #raw("w479522") and #raw("w854636"). The calculation at infinity accounts for the constant $k-2$. It is the same degree as in the logarithmic connection.]

#problems[
#exercise([The symbol of the operator])[
  Check the formula $D_j (l s)=l D_j s+f l' D_(j-1) s$ for $j>=1$ and affine linear $l$. Interpret both terms as forms in the same twist.
]

#exercise([Two points])[
  Verify the higher transversality assertion directly for two marks by using #xr("two-marks"). In characteristic $p$ explain why a first derivative test for a map into a Grassmannian would not by itself force the map to be constant.
]
]
