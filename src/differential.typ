#import "style.typ": *

= A geometric abc theorem <ch-differential>

#intro[Let $x$ vary on an algebraic curve. The binary entropy has a differential reading, even when the ground field has no order or logarithm. Counting the zeros and poles of a one-form extracted from this reading proves the geometric abc inequality. Its higher-dimensional version is a comparison of logarithmic canonical bundles.]

== The differential of a coefficient <sec-alg-fisher>

Let $K slash k$ be a field extension and write $Omega=Omega^1_(K slash k)$. In #xr("field-seq") we used ordinary differentials to impose a linear equation on the values of $beta$. We now differentiate the *coefficients* in that equation.

#prop([The algebraic Fisher tensor],key:"algebraic-fisher")[
  There is a natural $K$-linear map
  $ cal(F)_(K slash k):Krel(K) arrow.r Omega tensor_K Omega, quad
    eta_K (a) |-> sum_(a_i!=0) frac(dif a_i tensor dif a_i,a_i). $
  Its values are invariant under switching the factors. Over an ordered real subfield with $k=QQ$, tensoring with $RR$ gives the tensor in #xr("ch-fisher").
]

#proof[
  On $K tensor_ZZ K^times$ take the additive map
  $ Phi(u tensor t)=-dif u tensor frac(dif t,t). $
  For $c in K$ the difference $Phi(c w)-c Phi(w)$ is $-dif c tensor dx log(w)$, using relative differentials. This vanishes on the image of $beta$ by #xr("field-seq"), also in positive characteristic. Thus $Phi beta$ is linear. The formula follows from $beta(eta_K (a))=-sum a_i tensor a_i$. Invariance under the switch follows there and hence everywhere, since the merge differences of these values generate $Krel(K)$.
]

For $x!=0,1$ this reads
$ cal(F) E(x) = frac(dif x tensor dif x,x(1-x)). $
If $dif x!=0$, choose any $k$-derivation $partial$ with $partial x=1$. Contract the first factor. The resulting form is independent of the other values of $partial$ and equals
$ omega_x = frac(dif x,x(1-x)) = dif log(x slash (1-x)). $
Here $dif log f$ means the rational differential $dif f slash f$. No logarithm of a field element has been chosen.

== Counting zeros and poles <sec-mason>

Let $C$ be a smooth projective connected curve of genus $g$ over an algebraically closed field $k$. A nonconstant rational function $x$ gives a finite morphism $f:C arrow.r bb(P)^1$. Its height $h_C (x)$ is the degree of the polar divisor, equivalently the degree of $f$. Let $S=f^(-1) braces(0,1,infinity)$ as a set. Its size is the degree of the reduced union of these fibers.

#thm([Geometric abc],key:"mason")[
  If $dif x!=0$ then
  $ h_C (x) <= card S + 2g-2. $
  More precisely the effective divisor
  $ R_"log" = codiv(omega_x) + sum_(P in S)[P] - (x)_infinity $
  has degree $2g-2+card S-h_C (x)$. Equality holds exactly when $f$ is unramified off the three marked points and tame over them.
]

#proof[
  The differential is nonzero by assumption. At a zero of order $e$, write $x=t^e u$ with $u$ a unit in a local parameter $t$. Then $dif x$ has order at least $e-1$, with equality precisely if $e$ is nonzero in $k$. The denominator of $omega_x$ has order $e$, so the differential has at worst a simple pole. Use $1-x$ at a point over one. At a pole of order $e$ put $z=1 slash x$. The form becomes $dif z slash (1-z)$, of order at least $e-1$, with the same criterion for equality. At all other points the differential is regular and vanishes exactly at ramification points. These calculations prove effectivity and the equality criterion. The degree of a nonzero rational differential is $2g-2$, giving the assertion.
]

Equivalently, pullback gives an inclusion of line bundles
$ f^* Omega^1_(bb(P)^1) (log braces(0,1,infinity))
    arrow.r.hook Omega^1_C (log S). $
On a curve the logarithmic bundle consists of forms with at worst simple poles on the indicated set. On the target it has degree one. The section $dif t slash (t(1-t))$ of this bundle has a single zero at infinity as a *logarithmic* form. The extra zero there is why the degree of the map appears in the inequality.

#cor([Polynomials],key:"polynomial-abc")[
  Suppose $A+B=C$ in $k[t]$ with $A,B,C$ nonzero and coprime, and $(A slash C)'!=0$. Let $N$ be the number of distinct roots of $A B C$. Then
  $ max(ardeg A,ardeg B,ardeg C) <= N-1. $
]

#proof[
  The degree of the morphism $A slash C$ is $max(ardeg A,ardeg C)$ since the numerator and denominator have no common zero, and $ardeg B$ is bounded by that maximum. The finite marked fibers contribute $N$ points. The point at infinity contributes at most one. Apply #xr("mason") in genus zero.
]

#ex([Sharpness and Frobenius])[
  The identity $t^m+(1-t^m)=1$ has $N=m+1$ when $m$ is prime to the characteristic, and attains equality. In characteristic $p$, replace $m$ by $p^r$. The reduced set has size two on the affine line while the degree is $p^r$. All these functions have zero differential for $r>0$. Factoring off the inseparable degree is indispensable.
]

#prop([Several marked values])[
  With the same separability hypothesis and a set $B subset.eq bb(P)^1 (k)$ of $r>=3$ values,
  $ (r-2)h_C (x) <= 2g-2 + card f^(-1) B. $
]
#proof[
  Choose a coordinate with $infinity in B$. Replace $omega_x$ by $dif x slash product_(b in B without braces(infinity)) (x-b)$. At the finite marked values it has at worst simple poles. At a pole of order $e$ of $x$ it has order at least $(r-2)e-1$. Sum as before.
]

#source[This is the logarithmic form of #link("https://stacks.math.columbia.edu/tag/0C1B")[Riemann–Hurwitz], giving the Mason–Stothers theorem on the projective line. The entropy calculation identifies a natural differential furnishing the proof.]

== The simplex in higher dimension <sec-log-canonical>

Use affine coordinates $x_1,dots,x_d$ and set $x_(d+1)=1-sum_(i=1)^d x_i$. In $bb(P)^d$ let $B$ be the union of the $d+1$ closures of $x_i=0$ and the hyperplane $H$ at infinity. These $d+2$ hyperplanes are in general position. The complement parametrizes ordered choices with all entries nonzero.

#lem([Determinant of the tensor],key:"fisher-determinant")[
  In the indicated coordinates the matrix $G$ of $cal(F) eta(x)$ and its determinant are
  $ G_(i j)=frac(delta_(i j),x_i)+frac(1,x_(d+1)), quad
   det G=frac(1,product_(i=1)^(d+1) x_i). $
  The form $omega=(det G) dif x_1 ∧ dots ∧ dif x_d$ is a global logarithmic top form with zero divisor $H$ as a section of $omega_(bb(P)^d) (B)$.
]

#proof[
  Substitute $dif x_(d+1)=-sum_i dif x_i$ in #xr("algebraic-fisher"). The rank-one determinant formula gives
  $ det G=(product_(i=1)^d x_i)^(-1)
     (1+frac(sum_(i=1)^d x_i,x_(d+1))). $
  The parenthesis is $1 slash x_(d+1)$. On projective space the affine coordinate volume form has divisor $-(d+1)H$, as one checks in a coordinate chart at infinity. Each $x_i$ has divisor its zero hyperplane minus $H$. Thus $omega$ has simple poles on the $d+1$ hyperplanes of vanishing entries and no zero or pole along $H$. Allowing a simple pole on every component of $B$ leaves the claimed logarithmic zero.
]

#thm([Logarithmic comparison],key:"log-compare")[
  Let $Y$ be smooth projective integral of dimension $d$, and $f:Y arrow.r bb(P)^d$ dominant, generically finite and separable. Put $D=(f^* B)_"red"$. There is an effective divisor $R$ with
  $ K_Y + D ∼ f^* H + R, $
  where the relation denotes linear equivalence. In particular for any ample divisor $A$ on $Y$,
  $ (K_Y+D) dot A^(d-1) >= f^* H dot A^(d-1). $
]

#proof[
  Pullback of top forms is nonzero by separability. At a point on the target use local coordinates in which the marked hyperplanes through that point are coordinate divisors. The top forms with simple poles have a generator given by wedging the $dif log t_i$ for these coordinates and $dif t_j$ for the remaining ones. At a prime divisor on $Y$ any nonzero pullback of a coordinate is a unit times a power of a uniformizer $s$ at its generic point. Thus the corresponding logarithmic differential is a regular differential plus a multiple of $dif s slash s$. Only one such polar term can appear in the wedge. Outside $D$ pullback is regular.

  Consequently there is a nonzero map $f^* (omega_(bb(P)^d) (B)) arrow.r omega_Y (D)$, first checked at prime divisors and then everywhere by normality. Its zero divisor is the required $R$ by #xr("fisher-determinant"). Intersect with $A^(d-1)$.
]

#cor([Sections of the logarithmic canonical bundle])[
  Under the assumptions of #xr("log-compare"), for each $m>=1$,
  $ dimm H^0 (Y,ox_Y (m(K_Y+D))) >= binom(m+d,d). $
  In particular the logarithmic canonical divisor is big.
]

#proof[
  The pullback map on sections of $ox(m)$ is injective by dominance. Multiply by the $m$-th power of the nonzero section cutting out $R$. This gives the indicated injection. The dimension on the source counts monomials of degree $m$ in $d+1$ variables.
]

#ex([A surface])[
  For $d=2$ write $z=1-x-y$. The determinant in #xr("fisher-determinant") is $1 slash (x y z)$. The affine form is $dif x ∧ dif y slash (x y z)$. Interchanging the line at infinity with one of the coordinate lines gives another logarithmic form. On the original chart the ratio of these two sections is a nonzero constant times the affine coordinate defining that line. Thus one recovers a projective coordinate directly from changes of the marked face at infinity.
]

#memo([What changes in arithmetic])[
  In characteristic zero the geometric inequality used the differential of a nonconstant parameter. For a number field $K$, $Omega^1_(K slash QQ)=0$. Thus the Fisher reading used in this chapter vanishes identically even when the universal entropy is large. The prime directions in #xr("kz"), the integral obstruction in #xr("ch-different") and the carries in #xr("ch-witt") survive. To obtain an arithmetic inequality one needs a way to compare these local data simultaneously.
]

#problems[

#exercise([The defect divisor])[
  In #xr("mason"), express $R_"log"$ in terms of the usual ramification divisor and $f^* (0+1+infinity)$. Compute it for $x=t^m$ both when $m$ is invertible and after removing a purely inseparable factor.
]

#exercise([A family of logarithmic forms])[
  Show that permuting the $d+2$ hyperplanes and repeating the construction of $omega$ produces sections spanning $H^0 (bb(P)^d,omega_(bb(P)^d) (B))$. What are their divisors?
]

#exercise([The changing base field])[
  Take $K=k(C)$ in characteristic zero. Use the collision table in #xr("collision") with values in $K$ to express the right hand side of #xr("mason") through the support of the universal cost. Explain which argument breaks down in positive characteristic even for a separable map.
]
]
