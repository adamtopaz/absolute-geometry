#import "style.typ": *

= The conductor of an elliptic curve <ch-szpiro>

#intro[The ordered points $-b,0,a,infinity$ determine a double cover of the projective line. Away from two, their collisions are exactly the bad primes of the resulting elliptic curve. We will use the minimal model to compare the reduced collision divisor with a conductor, and then use the equation between the two modular invariants and the discriminant to go back.]

== A double cover of the four-pointed line <sec-frey>

Take coprime positive integers $a,b$ and $c=a+b$. The elliptic curve
$ E_(a,b): quad Y^2=X(X-a)(X+b) $
has a degree-two map to the $X$-line, branched at the four indicated points. Putting $t=(X+b) slash c$ gives
$ Y^2=c^3 t(t-1)(t-b slash c). $
Thus the curve becomes the Legendre curve of parameter $b slash c$ after adjoining a square root of $c$.

#prop([Local data of the double cover],key:"frey-data")[
  The given equation has
  $ c_4=16(a^2+a b+b^2), quad Delta=16(a b c)^2. $
  It is minimal at every odd prime. At an odd prime $p$ its reduction is multiplicative if $p ∣ a b c$ and good otherwise. At a good odd prime put $l=(p-1) slash 2$ and let $chi_p$ be the quadratic character. Then
  $ p+1-card E_(a,b)(FF_p) equiv
    chi_p (c)(-1)^l P_l (b slash c) mod p, $
  where $P_l$ is the polynomial of #xr("maximal-line").
]

#proof[
  The discriminant is sixteen times the squared product of the differences of the three finite roots. For $Y^2=X^3+u X^2+v X$ one has $c_4=16(u^2-3v)$, giving the formula. At an odd prime dividing $a b c$ exactly two roots coincide, and $c_4$ is a unit. The reduced cubic has a node. Such a model is already minimal, as lowering the discriminant would require divisibility of $c_4$ by $p^4$. The assertion at every other odd prime follows from the discriminant. For the trace, the quadratic character sum for the double cover is multiplied by $chi_p (c^3)=chi_p (c)$ when passing from the Legendre equation to this one. Use #xr("legendre-trace").
]

We will need a few standard facts about minimal Weierstrass equations over $QQ$. For clarity we specify all the input about conductors used below.

#ext([Minimal equations and conductor exponents],key:"conductor-classical")[
  An elliptic curve $E slash QQ$ has an integral Weierstrass equation whose discriminant $Delta$ divides the discriminant of every integral equation for $E$. Write $c_4,c_6$ for its invariants and $N_E$ for its conductor. The invariants satisfy
  $ c_4^3-c_6^2=1728 Delta. $
  Changing the equation scales $c_4,c_6,Delta$ by the fourth, sixth and twelfth powers of the same nonzero rational number. The exponent of $p$ in $N_E$ is zero at good reduction and one at multiplicative reduction. At additive reduction it is at least two. At two it is at most eight.
]

#source[For the minimal model and conductor conventions see #link("https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=10")[Sutherland, _Elliptic Curves_, Lecture 24, §§24.7–24.8], especially the discussion on #link("https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13")[page 13]. For the reduction criterion compare Silverman, _The Arithmetic of Elliptic Curves_, VII.5.]

#cor([The reduced support controls the conductor],key:"frey-conductor")[
  For $E_(a,b)$ one has
  $ N_E<=2^8 rad(a b c), quad
    abs(c_(4,"min"))^3 >= (3 slash 4)^3 c^6. $
]

#proof[
  The first assertion follows from the odd reduction types. In passing from the displayed equation to the minimal one, the scaling factor by which we divide the invariants is an integer since its twelfth power is an integer. Only the prime two can divide it. The integer $a^2+a b+b^2$ is odd for a primitive pair, so the scaling factor divides two. It follows that $abs(c_(4,"min"))>=a^2+a b+b^2=c^2-a b>=3c^2 slash 4$.
]

== Removing the common divisor <sec-szpiro-gcd>

Now let $E$ be any elliptic curve over $QQ$, with the invariants of a minimal equation. Completing the square and translating the cubic to remove its quadratic term, then clearing denominators by a scaling by six, gives the integral equation
$ y^2=x^3-27c_4 x-54c_6 $
with discriminant $6^12 Delta$. Equivalently, the unscaled short coefficients are $-c_4 slash 48$ and $-c_6 slash 864$. For $p>=5$ the scaled equation is still minimal. At a bad prime in this range its reduced cubic has a triple root exactly when $p ∣ c_4$ and hence $p ∣ c_6$. This is the additive case.

#lem([Bounds from minimality],key:"minimality-c")[
  Put $alpha=v_p (c_4)$ and $beta=v_p (c_6)$, allowing infinity at zero. At least one of the following alternatives holds at each prime in the indicated range.
  $ cases(
    alpha<=3 " or " beta<=5 & (p>=5),
    alpha<=7 " or " beta<=11 & (p=2,3).
  ) $
]

#proof[
  If the first pair of inequalities both failed, scaling the short equation down by $p$ would keep it integral and lower the local minimal discriminant. In the second case a scaling down by $p^2$ would keep it integral and lower its discriminant exponent by $24$, more than the $12$ introduced by the scaling by six. Both conclusions contradict minimality.
]

Assume $c_4 c_6!=0$. Put
$ A=c_4^3, quad B=c_6^2, quad C=1728 Delta, quad
  g=gcd(abs(A),B). $
The signed triple $A=B+C$ divided by $g$ is primitive. Let $R=rad(abs(A B C) slash g^3)$.

#lem([Local comparison with the conductor],key:"conductor-radical")[
  $ g R <= 6^4 N_E abs(c_4 c_6). $
]

#proof[
  Write $f=v_p (N_E)$ and $u=v_p (g)=min(3alpha,2beta)$. For any nonnegative integers $alpha,beta$ one has
  $ u-alpha-beta <= min(alpha slash 2,beta slash 3). $
  This follows by considering which of $3alpha,2beta$ is smaller. Since the left side is integral, #xr("minimality-c") bounds it by one for $p>=5$ and three for $p=2,3$.

  At $2,3$ the extra exponent of $R$ is at most one, covered by $6^4$. At an additive prime $p>=5$ we have $f>=2$ and again the extra exponent is at most one. At a multiplicative prime $p>=5$, $alpha=0$ and $u=0$, so $f=1$ suffices. At a good prime $p>=5$ we have $p ∤ C$, hence $u=0$. Here any contribution from $R$ already occurs in $c_4 c_6$. This proves the claimed divisibility, hence the inequality.
]

== The modified Szpiro inequality <sec-szpiro>

#thm([Equivalence with rational abc],key:"szpiro")[
  The rational abc inequality for every positive exponent loss is equivalent to the following assertion. For every $eps>0$ there is $C_eps$ such that all elliptic curves over $QQ$ satisfy
  $ max(abs(c_4)^3,c_6^2,1728 abs(Delta))<= C_eps N_E^(6+eps). $
  In particular this bound follows from #xr("global-vanishing"). Its constant is effective for positive rational $eps$ under the explicit input of #xr("sec-explicit-scale").
]

#proof[
  Suppose first that abc holds. Call the maximum on the left $H$. When $c_4 c_6!=0$, reorder the absolute values of the primitive triple above to give a sum of positive coprime integers. Its largest entry is $H slash g$. With $0<delta<1 slash 5$, abc and #xr("conductor-radical") give
  $ H &<=g K_delta R^(1+delta) \
      &<=K_delta g^(-delta) (6^4 N_E H^(5 slash 6))^(1+delta). $
  We used $abs(c_4 c_6)<=H^(1 slash 3+1 slash 2)$. Drop $g^(-delta)<=1$ and solve for $H$. The resulting conductor exponent is
  $ frac(6(1+delta),1-5delta)=6+frac(36delta,1-5delta). $
  Take $delta=eps slash (36+5eps)$.

  If either invariant vanishes then $H=1728 abs(Delta)$ equals the absolute value of the other power. At $p>=5$ any prime contributing to $H$ is additive, and its exponent in $H$ is at most ten by #xr("minimality-c"). At two and three these exponents are at most twenty-two. Thus $H<=6^22 N_E^5$.

  Conversely apply the stated bound with exponent loss $6delta$ to $E_(a,b)$. By #xr("frey-conductor"),
  $ (3 slash 4)^3 c^6<=C_(6delta)(2^8 rad(a b c))^(6+6delta). $
  Taking sixth roots gives abc. All the changes of constants are explicit.
]

The exponent six comes from $1-1 slash 3-1 slash 2$. The two exponents three and two in the relation between modular invariants arise from the weights four and six of $c_4,c_6$ in weight twelve. The same elliptic curve also sees the entropy class of #xr("log-DI") through the trace formula of #xr("frey-data"). These are distinct comparisons, one with reduced support over all primes and one with a Frobenius trace at a fixed prime.

#source[For the modified Szpiro ratio and the classical equivalence see #link("https://arxiv.org/pdf/2104.10817#page=1")[Barrios, _Lower bounds for the modified Szpiro ratio_]. Including $1728 abs(Delta)$ in the maximum changes its size by at most a factor of two.]

#problems[
#exercise([One small triple])[
  For $1+8=9$ compute the displayed invariants of $E_(1,8)$ and its reduction types at odd primes. Compute the traces at five and seven by counting points, then check #xr("frey-data").
]

#exercise([The exponent at an additive prime])[
  List all pairs $(alpha,beta)$ with $p>=5$ allowed by #xr("minimality-c") for which $min(3alpha,2beta)-alpha-beta=1$. Decide when the local estimate for $g R$ uses both conductor powers.
]

#exercise([An effective isomorphism bound])[
  Fix $N$ and bound the number of $QQ$-isomorphism classes of elliptic curves of conductor at most $N$ using #xr("szpiro") and the short equation. How much overcounting comes from ignoring the relation with the discriminant?
]
]
