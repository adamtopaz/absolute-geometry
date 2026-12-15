#import "style.typ": *
#let KS=math.op("KS")

= Variation of a four-pointed line <ch-kodaira>

#intro[The differential in the proof of geometric abc has a moduli interpretation. It measures the infinitesimal variation of a four-pointed line. In arithmetic the first analogue of this variation depends on a lift of Frobenius. We compute the change of lift explicitly. It is the finite entropy polynomial. Its cohomology class will give a logarithmic connection, a Kodaira–Spencer isomorphism and the Hasse invariant of an elliptic curve.]

== The moving fourth section <sec-ks-classical>

Let $X=bb(P)^1$, $D=braces(0,1,infinity)$ and $U=X without D$. Write
$ Lambda=Omega_X^1 (log D) iso ox_X (1). $
The coordinate $x$ on $U$ represents the ordered pointed curve
$ (bb(P)^1;0,1,infinity,x) $
as in #xr("sec-four-points"). We use $t$ as coordinate on the moving pointed curve, keeping $x$ for the parameter. One can compactify the universal family over $X$ by blowing up the three intersections of the moving section $t=x$ with the constant sections in $bb(P)^1_t times X$. At each of the three fibers, the two colliding sections then meet the exceptional line at distinct points. The old component and the exceptional line meet in a node. Each component has three distinguished points counting the node. In local coordinates the smoothing is $u v=x$ near the collision at zero, and the other two have the same description with a local boundary parameter.

#prop([The ordinary Kodaira–Spencer map],key:"ordinary-KS")[
  With $B=0+1+infinity+x$ on the fiber $Y=bb(P)^1_t$, the variation map
  $ KS_x:T_x U arrow.r H^1 (Y,T_Y (-B)) $
  is an isomorphism. For a family with parameter $x=f(s)$ it is composed with $d f$. The cotangent map on the base extends for a separable map of smooth curves to the logarithmic comparison
  $ f^* Lambda arrow.r Omega_C^1 (log (f^*D)_"red") $
  of #xr("mason").
]

#proof[
  A first-order change of the four points is a tuple of tangent vectors at them. A vector field on $Y$ gives the change induced by an infinitesimal change of coordinate. The exact sequence
  $ 0 arrow.r T_Y (-B) arrow.r T_Y arrow.r T_Y |_B arrow.r 0 $
  identifies the quotient of these motions by global vector fields with the indicated cohomology, since $T_Y iso ox(2)$ has vanishing first cohomology. Explicitly, extend each prescribed velocity locally to a vector field. Differences on overlaps give the connecting cocycle, precisely the obstruction to one coordinate change trivializing all the motions.

  A vector field is uniquely prescribed by its values at the first three points, by interpolation of a quadratic in an affine coordinate, using the reciprocal coordinate at infinity. The remaining motion is exactly the fourth velocity. This proves the isomorphism and its behavior under a change of base. For the logarithmic extension, a smoothing parameter pulled back as $s^e u$ with $u$ a unit has logarithmic derivative $e dif s slash s+dif u slash u$. This is regular as a logarithmic form. Agreement on the dense open determines the extension.
]

#source[For the compactification $overline(M)_(0,4) iso bb(P)^1$ and its three special fibers see #link("https://math.stanford.edu/~vakil/files/notices/ams4.pdf#page=8")[Vakil, _The moduli space of curves and its tautological ring_]. We use only the displayed pointed family and its explicit infinitesimal calculation.]

== Three divisibilities from one form <sec-ks-wronskian>

Choose local homogeneous coordinates $A,B$ for the parameter, put $C=A+B$ and write $x=A slash C$. For coordinates that are local functions set
$ W(A,B)=B dif A-A dif B. $
Direct calculation gives
$ W(A,C)=W(A,B), quad W(C,B)=W(A,B), $
$ W(u A,u B)=u^2 W(A,B), quad
  frac(dif x,x(1-x))=frac(W(A,B),A B). $
Thus #xr("algebraic-fisher") and the cotangent of the Kodaira–Spencer map above lead to the same expression.

#thm([A homogeneous form of geometric abc],key:"wronskian-abc")[
  Let $A,B$ be sections without a common zero of a line bundle $L$ on a smooth projective curve $Y$ over an algebraically closed field. Suppose $A slash (A+B)$ is nonconstant and separable. Then $W(A,B)$ is a nonzero section of $L^2 tensor Omega_Y^1$. Its divisor contains
  $ E=codiv(A B C)-codiv(A B C)_"red". $
  Consequently $ardeg L<=2g(Y)-2+ardeg codiv(A B C)_"red"$.
]

#proof[
  The scaling identity proves the line bundle assertion and the last identity gives nonvanishing. At a zero of order $e$ of $A$, the term $dif A$ has order at least $e-1$, and so does the entire form. Interchange $A$ and $B$ or use $W(A,C)$ at the other two divisors. They have disjoint supports by the assumption of no common zero. Compare degrees,
  $ 3 ardeg L-ardeg codiv(A B C)_"red" <= 2 ardeg L+2g(Y)-2. $
]

The numerical features of this proof matter. A form of homogeneous degree *two* receives the excess multiplicities from *three* divisors. A form of degree three with the same orders would give no height estimate. The arithmetic construction must reproduce both the gain $e-1$ at a contact of order $e$ and the degree two bound.

== First Witt variation <sec-ks-first>

Fix an odd prime $p$. For an ordered pair of length-two Witt vectors over an algebra over $FF_p$ write
$ K(A,B)=B_0^p A_1-A_0^p B_1. $
The second digit in these formulas is the coefficient of $V$ in Witt coordinates. Thus on integers localized at $p$ it is $(a-a^p) slash p$ modulo $p$, as follows by lifting the first digit multiplicatively modulo $p^2$.

#prop([The change of coordinate term],key:"witt-KS")[
  If $B_0$ is invertible, the second digit of $A slash B$ is $K(A,B) slash B_0^(2p)$. For a Witt scalar $U$,
  $ K(U A,U B)=U_0^(2p) K(A,B). $
  For the Witt sum $C=A+_W B$,
  $ K(A,C)=K(A,B)+A_0^p C_p (A_0,B_0), $
  where $C_p (a,b)=((a+b)^p-a^p-b^p) slash p$ is formed over the integers before reduction.
]

#proof[
  In length two over an algebra over $FF_p$ the second digit of a product is $u_0^p v_1+v_0^p u_1$. Solve $A=B(A slash B)$ for the quotient formula. In the simultaneous product the terms with $U_1$ cancel. Finally $C_1=A_1+B_1-C_p (A_0,B_0)$ by #xr("witt-ring"). Substitution gives the claim.
]

#ex([Where the first variation fails],key:"first-failure")[
  If $A=Y^e Z$ is a Witt product, then $K(A,B)$ is divisible by $Y_0^(p(e-1))$. Indeed
  $ A_1=Y_0^(p e) Z_1+e Z_0^p Y_0^(p(e-1)) Y_1. $
  The same conclusion holds when the factorization is imposed on $B$. But put $C=Y^e Z$ and $B=C-A$. As a polynomial in $c$, $C_p (a,c-a)$ has constant term zero and linear term $-a^(p-1)c$. Thus for generic $A,Z$ with $A_0 Z_0!=0$ the extra term in #xr("witt-KS") has order exactly $e$ in $Y_0$. For $e>=2$ we have $e<p(e-1)$. The bound at the third divisor fails for $K(A,B)$, even though it holds for $K(A,C)$.
]

This error is intrinsic to changing a multiplicative choice of lift. We next compute its class globally on the compactified parameter line.
== Entropy as an obstruction class <sec-log-frobenius>

Now $X=bb(P)^1_(FF_p)$ with the same three marked points. Lift this pair to the standard one over $ZZ slash p^2 ZZ$. Denote absolute Frobenius on $X$ by $F$. Put
$ E=F^* (T_X (-log D))=(F^* Lambda)^"∨". $
Here the superscript denotes the dual. Equivalently $E$ is $ox_X (-p)$. Its sections in the frame dual to $F^* dif x$ are sections of $F^* T_X$ vanishing to order at least $p$ along each marked point.

#defn([Boundary compatible lift],key:"log-F")[
  On an open set a lift of Frobenius is a morphism of the lifted open set over $ZZ slash p^2 ZZ$ reducing to $F$. It respects the logarithmic boundary if for each local equation $t$ of a marked section its pullback is $t^p$ times a unit congruent to one modulo $p$.
]

Changing the local equation by a unit does not affect the condition, since Frobenius on units reduces to the Frobenius power. On the two opens $U_0=X without braces(1)$ and $U_1=X without braces(0)$ take respectively
$ tilde(F)_0^* x=x^p, quad
  tilde(F)_1^* (1-x)=(1-x)^p. $
Both respect the boundary on their domains, including infinity as seen in reciprocal coordinates.

#thm([The logarithmic Frobenius class],key:"log-DI")[
  The local boundary compatible lifts form a torsor for $E$. With the order of the two opens just specified its class $epsilon_p in H^1 (X,E)$ is represented in the affine frame by
  $ h_p (x)=C_p (x,1-x)=sum_(k=1)^(p-1) frac(x^k,k). $
  The class is nonzero. In the residue pairing with the dual space
  $ H^0 (X,Omega_X^1 tensor F^* Lambda) iso H^0 (X,ox_X (p-2)) $
  its functional, up to the common sign convention for the trace, is
  $ g |-> -integral_0^1 g(x) dif x quad (ardeg g<=p-2). $
  The integral here means formal polynomial integration. All denominators are units modulo $p$.
]

#proof[
  For two lifts subtract their pullbacks and divide by $p$ before reducing. The result $d$ on functions is independent of the lift of the input function and satisfies
  $ d(f g)=f^p d(g)+g^p d(f). $
  This is a linear functional on $F^* Omega_X^1$. On a local boundary parameter $t$ its value must be divisible by $t^p$, which is exactly the extension condition to $F^* Lambda$. Conversely adding $p$ times any such functional to a lift gives a new lift, since all products of the corrections vanish. Thus the differences give the asserted torsor. Its cocycle on $x$ is
  $ frac(1-(1-x)^p-x^p,p)=C_p (x,1-x). $
  Expanding the binomial coefficients gives the stated polynomial modulo $p$. For example the coefficient of $x^k$ is the reduction of $(-1)^(k+1) binom(p-1,k-1) slash k$.

  A global lift on the affine line would have $x |-> x^p+p v(x)$ for a polynomial $v$ modulo $p$. At zero, $x^p$ divides $v$. At infinity the correction in the reciprocal coordinate is $-x^(-2p) v(x)$, which must vanish to order at least $p$ there. Hence $v=c x^p$. At one it must agree with $h_p$ modulo $(1-x)^p$. But $h_p (1)=0$ and $h_p$ has a simple zero there, by the expansion at zero and the symmetry $x ↦ 1-x$. This is impossible.

  Represent a dual section by
  $ g(x) dif x tensor frac(F^* dif x,x^p (1-x)^p). $
  Regularity at infinity is exactly the displayed degree bound. Pairing the cocycle with this section gives a differential on the overlap. The residue at zero is well defined on its class, since a coboundary is a difference of forms regular away from just one point each, hence with zero residues. This gives the usual trace on $H^1 (X,Omega_X^1)$ up to orientation. For $g=x^i$ the residue is the coefficient of $x^(p-1-i)$ in $h_p$, as $(1-x)^(-p)$ is one modulo $x^p$. This coefficient is $1 slash (p-1-i)=-1 slash (i+1)$ in $FF_p$, as required.
]

For example at $p=5$ the polynomial is $x+3x^2+2x^3+4x^4$. The defining formula for $C_p$ in #xr("defect-map") gives this cocycle before we take cohomology. Thus the entropy of a variable binary choice measures the failure of logarithmic Frobenius lifts to glue.

#source[For the deformation-theoretic comparison with the Kodaira–Spencer class see #link("https://arxiv.org/abs/1403.2025")[Dupuy, _Deligne–Illusie Classes I_] and #link("https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1086.pdf#page=6")[Dupuy and Zureick-Brown]. We impose the indicated logarithmic condition and use the explicit cocycle of this particular marked curve.]

== A rank-two bundle and its distinguished line <sec-entropy-extension>

Let $p=2n+1$. Form the extension corresponding to $epsilon_p$,
$ 0 arrow.r ox_X e arrow.r cal(H) arrow.r F^* Lambda arrow.r 0. $
In concrete terms choose local splittings $s_i$ and glue by
$ s_1 (v)-s_0 (v)=epsilon_(0 1) (v) e $
where $epsilon_(0 1) (F^* dif x)=h_p (x)$. Define the polynomial
$ P_n (x)=sum_(j=0)^n binom(n,j)^2 x^j in FF_p [x]. $

#thm([Maximal line],key:"maximal-line")[
  The bundle $cal(H)$ has a unique subline of maximal degree $n+1$. Its quotient has degree $n$. The projection of this subline into $F^* Lambda$ is given, up to scalar, by $P_n$ in the standard polynomial coordinates on $ox_X (n)$.
]

#proof[
  Twist the extension by $ox_X (-d)$ with $d>0$. Sections of $cal(H)(-d)$ inject into the polynomials of degree at most $p-d$ and their image is the kernel of the connecting map to $H^1 (ox_X (-d))$. Its pairing with polynomials of degree at most $d-2$ is, by #xr("log-DI"),
  $ (u,v) |-> -integral_0^1 u(x)v(x) dif x. $
  Indeed, to compute the boundary of $u$ one subtracts its two local lifts, multiplying the cocycle by $u$, and then contracts with $v$. We use a common identification $Lambda iso ox_X (1)$ given by the section $dif x slash (x(1-x))$ whose logarithmic divisor is infinity.

  At $d=n+2$ this matrix contains the square block
  $ (frac(1,i+j+1))_(0<=i,j<n) $
  up to sign. It is invertible modulo $p$. A linear dependence of its columns gives a rational function $sum_(j=0)^(n-1) c_j slash (T+j+1)$ vanishing at $0,dots,n-1$. Its numerator has degree at most $n-1$ and the poles are distinct and disjoint from the test points. The numerator vanishes identically and every $c_j$ is zero. Thus there is no section at $d=n+2$, or at any larger $d$ by multiplication by a nonzero section of a suitable twist.

  At $d=n+1$ the same block gives a kernel of dimension exactly one. Its generator is the reduction of
  $ frac(1,n!) frac(dif^n,dif x^n) (x^n (1-x)^n). $
  Indeed the first $n$ moments vanish by integration by parts over $QQ$. The boundary terms vanish and the degrees of the integrands are at most $2n-1=p-2$, so these identities reduce modulo $p$. The coefficient of $x^j$ is $(-1)^j binom(n,j) binom(n+j,j)$, which reduces to $binom(n,j)^2$ because $n equiv -n-1 mod p$.

  The nonzero map $ox(n+1) arrow.r cal(H)$ has no zeros since otherwise saturation would give a subline of still larger degree. This argument can also be made over the algebraic closure, where the same matrices have the same ranks. The quotient is a line of degree $p-(n+1)=n$, and uniqueness follows from the one-dimensional kernel.
]

#cor([Splitting])[
  As a vector bundle $cal(H) iso ox(n+1) ⊕ ox(n)$. The first summand is intrinsic. The choice of a complement is not unique.
]

#proof[
  The extension of $ox(n)$ by the maximal line splits since $H^1 (ox(1))=0$. Splittings differ by $H^0 (ox(1))$.
]
== A logarithmic Kodaira–Spencer isomorphism <sec-log-KS>

For a bundle $cal(H)$ with logarithmic connection $nabla$ and a subline $L$, the second fundamental form is the composite
$ L arrow.r.hook cal(H) arrow.r^(nabla) cal(H) tensor Lambda
  arrow.r (cal(H) slash L) tensor Lambda. $
It is linear over functions because the term containing the differential of a function disappears in the quotient. This is the Kodaira–Spencer map of a filtered bundle with a connection in rank two.

#thm([Maximal variation],key:"entropy-KS")[
  The Frobenius lifts defining the entropy cocycle give $cal(H)$ an integrable logarithmic connection. For its maximal subline $L$ the map
  $ KS:L arrow.r (cal(H) slash L) tensor Lambda $
  is an isomorphism.
]

#proof[
  The differential of a lift of Frobenius is divisible by $p$. Dividing before reduction gives a well-defined map
  $ zeta_i:F^* Lambda arrow.r Lambda, quad
    F^* dif t |-> frac(dif tilde(F)_i^* t,p) mod p. $
  More explicitly, write the lift as $t^p+p u$. Then the value is $t^(p-1) dif t+dif u$. Replacing the lift of the input $t$ by $t+p v$ adds $dif(v^p)=0$ after reduction. The product rule gives linearity on the Frobenius pullback. At a boundary coordinate $u=t^p w$, the image of $F^* dif log t$ is $dif log t+dif w$. Hence the map has at most logarithmic poles.

  Declare $nabla e=0$. For a frame $v$ of $Lambda$ use the formula
  $ nabla s_i (F^* v)=e tensor zeta_i (F^* v), $
  extending by the Leibniz rule. A change of the initial frame scales $F^*v$ by a Frobenius power with zero differential. On an overlap the difference of the two $zeta_i$ on such a frame is the differential of $epsilon_(0 1)(F^* v)$, so this is exactly the transformation law for the local splittings of $cal(H)$. The connection is integrable since the base is a curve.

  A direct calculation detects its invariant lines. At the generic point let $partial=dif slash dif x$. The $p$th iterate of this derivation is zero on $FF_p (x)$, because it is a derivation and kills $x$. The $p$-curvature in this direction is the linear operator
  $ psi(partial)=nabla_partial^p-nabla_(partial^p). $
  Linearity follows by the iterated Leibniz rule in characteristic $p$. In the frame $e,s_0 (F^* dif x)$ the first vector is killed and the second goes to
  $ partial^(p-1) (x^(p-1)) e=(p-1)! e=-e. $
  The last identity follows by pairing nonzero field elements with their inverses. Thus the only invariant line for this operator is the line generated by $e$.

  If $KS$ were zero the maximal line would be preserved by the connection and hence by $psi(partial)$. It would equal the line of $e$ generically, contradicting the nonzero projection of #xr("maximal-line"). Finally both sides of $KS$ have degree $n+1$. A nonzero map between line bundles of the same degree on this curve is an isomorphism.
]

#cor([Simple zeros],key:"simple-legendre")[
  The polynomial $P_n$ has $n$ different geometric roots, all in $U$.
]

#proof[
  Locally write a generator of $L$ as $a e+b s_i (F^* v)$ with $v$ a local frame of $Lambda$. At a zero of $b$ the coefficient $a$ is a unit. In the quotient the second fundamental form there is represented by $dif b$ times the class of $s_i (F^* v)$. At a multiple zero this vanishes. At a boundary point every regular differential has zero value in the logarithmic cotangent fiber, since $dif t=t dif log t$. Both cases contradict #xr("entropy-KS"). The zeros in question are precisely those of the projection in #xr("maximal-line").
]

#source[This is the rank-two calculation behind exponential gluing of local inverse Cartier transforms. For the general construction see #link("https://arxiv.org/abs/1205.6599")[Lan, Sheng and Zuo, _An inverse Cartier transform via exponential in positive characteristic_]. In the present case the only off-diagonal term has square zero, so the gluing and connection can be checked directly.]

== The Legendre family and a Frobenius trace <sec-legendre>

The double cover of the pointed line ramified at its four sections is the elliptic curve
$ E_x: y^2=t(t-1)(t-x)=f_x (t) $
with the point at infinity. Here $x$ is any geometric point of $U$. The Hasse invariant in a chosen frame is the scalar of the Frobenius-semilinear map on $H^1 (E_x,ox_(E_x))$.

#thm([From the entropy class to a trace],key:"legendre-trace")[
  In the frame given by the class of $y slash t$, the Hasse invariant is $(-1)^n P_n (x)$. For $x in U(FF_p)$ one has
  $ p+1-card E_x (FF_p) equiv (-1)^n P_n (x) mod p. $
]

#proof[
  Cover the curve by the inverse images of the two affine coordinate charts in the $t$-line. Over the first, functions have the form $a(t)+y b(t)$. Over the other, they have the form $a(1 slash t)+(y slash t^2)b(1 slash t)$. The second equation follows by putting $z=1 slash t$, $w=y slash t^2$, so $w^2=z(1-z)(1-x z)$. In the Čech quotient of the overlap all Laurent monomials disappear except $y slash t$. Thus Frobenius takes the generator to the class of
  $ frac(y^p,t^p)=frac(y f_x (t)^n,t^p). $
  The coefficient that survives is $[t^(p-1)] f_x (t)^n$. Expanding $(t-1)^n (t-x)^n$ at degree $n$ gives $(-1)^n P_n (x)$.

  Over $FF_p$ the number of solutions for $y$ at a given $t$ is congruent to $1+f_x (t)^n$. The sum of a positive power of $t$ over the field is zero unless its exponent is divisible by $p-1$, in which case it is $-1$. The degree $3n$ is less than $2(p-1)$ and the constant term vanishes. Summing and including the point at infinity proves the trace formula.
]

#ex([The prime five])[
  Here $n=2$ and $P_2 (x)=1+4x+x^2$. At $x=2$ its value is $3$ modulo five. The values of $t(t-1)(t-2)$ at $t=0,1,2,3,4$ are $0,0,0,1,4$ modulo five. The curve has eight points including infinity, and its trace is $-2 equiv 3 mod 5$.
]

#source[The Hasse polynomial for the Legendre family is classical. See #link("https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Husemoller.pdf#page=284")[Husemöller, _Elliptic Curves_, on the Deuring polynomial]. The computation here also identifies it with the moment kernel of the entropy class in #xr("log-DI").]

#memo([The arithmetic question that remains])[
  The line $L$ and its Kodaira–Spencer isomorphism live on the parameter curve in each characteristic. The trace formula here is modulo $p$. Neither gives a global bound for an integral point moving through different residue characteristics. The homogeneous argument of #xr("wronskian-abc") suggests what to construct next. We need sections on higher arithmetic jets with simultaneous contact at all three marked divisors, control of their degree and a reason why enough such sections cannot vanish at the arithmetic point.
]

#problems[
#exercise([A fourth collision])[
  Replace the parameter $x$ by $1 slash x$. Compute the change in the cocycle of #xr("log-DI") and its tangent frame. Explain why lifting the ordered markings is independent of the cross-ratio coordinate.
]

#exercise([The hypergeometric equation])[
  Verify directly from the coefficients that $x(1-x)P_n''+(1-2x)P_n'-P_n slash 4=0$ in characteristic $p$. Use the degree bound to give a second proof that all roots in $U$ are simple.
]

#exercise([One more marking])[
  Prescribe a fourth distinct constant marked point over $FF_p$. Prove that the obstruction for the four boundary points maps to $epsilon_p$ on forgetting the last one. Compute the dimensions of the two obstruction spaces.
]
]
