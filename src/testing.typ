#import "style.typ": *
#let err=math.op("E")
#let arch=math.op("A")
#let sd=math.op("sd")
#let cov=math.op("cov")

= Testing the three-point solution <ch-testing>

#intro[The four-point inequality involves an output filtration which still depends on the test at the fourth point. We now remove that dependence from the main term. The variance in the exact coefficient of the fourth mark pays for the change. For a test with just the weights zero and one, the resulting quadratic error vanishes.]

== Removing the new mark <sec-remove-fourth>

Keep the data of #xr("ch-fourpoints"). Write $Y_3$ for the output at $(1:-1)$ of the three original marks. Write $Y$ for the four-point output at the same point. Set $l=log c$, $L_0=log(2m)$, $sigma=sd(Z)$ and $sigma_3=sd(Y_3)$. We continue to write $omega=sum_j j w_j$.

#lem([Two variance identities],key:"four-variance")[
  One has
  $ d(Y^circ,Y_3^circ)<=sigma, quad
     w(w-1)+omega=3omega-sigma^2. $
]

#proof[
  Compare the fourth mark $Z$ to a fourth mark of weight zero. By #xr("slope-lipschitz"), $d(Y,Y_3)<=norm(Z)$. The two output means differ by $eta=av(Z)$. Subtract $eta^2$ from the squares of both sides using the pair law. For the second formula use $xi=S-z$ from #xr("sec-taylor-real"). Its variance is $sigma^2$, its mean is $w$, and $2omega=bb(E) xi^2-w$.
]

#thm([A test against the old output],key:"test-old-output")[
  For the arithmetic contacts $B$ and $A_infinity$ of #xr("ch-fourpoints"),
  $ -D_nu (Z)+B+A_infinity <= & D_3-D_nu (Y)+[Y_3,Z]_(a+c) \
        & +3omega l+60 m^2 L_0. $
  Suppose in addition that $-D_nu (X)<=M sd(X)$ for all finite $X$, with $M>=0$. Then
  $ -D_nu (Z)+B+A_infinity <= & D_3+M(sigma_3+sigma) \
          &+ (sigma_3 sigma+3omega) l+61m^2 L_0. $
]

#proof[
  Recall the estimate before Cauchy–Schwarz in #xr("four-lower"),
  $ h_nu (A') >= D_nu (Y)+(m+mu)w log(a+c)-[Y,Z]_(a+c)-14m^2 L_0. $
  By the mixed estimate of #xr("busemann-estimates") applied between the origin and the centered local direction of $Z$,
  $ abs([Y,Z]_(a+c)-[Y_3,Z]_(a+c))
     <=d(Y^circ,Y_3^circ) sigma log(a+c)<=sigma^2 (l+log 2). $
  Insert these estimates in #xr("four-upper"). Drop the nonpositive term $(m+mu)w(l-log(a+c))$. The two occurrences of $sigma^2 l$ cancel by #xr("four-variance"). The error $sigma^2 log 2$ is at most $m^2 L_0$.

  Finally $sd(Y)<=sigma_3+sigma$ by the triangle inequality, and #xr("integer-contact") gives the upper bound $sigma_3 sigma(l+log 2)$ for the remaining contact. As $sigma_3<=3R$ and $sigma<=S$, this gives the second assertion.
]

In the original model we can take $M=0$. For independent changes at primes the constant in #xr("block-bound") applies. The expression for the three-point output is independent of $a,b,c$ when the original flags are fixed.

== A lower bound at the real place <sec-aligned-real>

Write $cov(X,Y)=⟨X^circ,Y^circ⟩$ for the covariance in the pair law. At finite primes #xr("integer-contact") bounds the contact below by the covariance times the logarithm of the integer. At the real place the following approximation suffices.

#prop([Keeping the intersections],key:"arch-covariance")[
  For integral weights in $[-S,S]$ and $[-R,R]$ with $R,S>=1$ and $x in QQ$, $abs(x)>=1$, one has
  $ arch_x (Z,Z_0;S,R)>=log abs(x) cov(Z,Z_0)-10 S R log(2R+1). $
]

#proof[
  For one subspace $U$ write $u=r(U)$ and take the subdomain
  $ S'=⨁_(i=-R)^R (U sect Z_0 (i)) $
  of the Laurent row $f_x$ restricted to outputs in $U$. Its image is $U$ by the bottom coordinate. By #xr("map-comparison") applied to the identity inclusion,
  $ e_x (U;Z_0,R)>=err(f_x,S')-(2R+1)log 3. $
  Use the bidiagonal matrix in #xr("laurent-kernel") on this nested list. The proof works with the bottom summand $U$ in place of $W$. The scalar discrepancy there is $-R u log abs(x)$. The remaining domain of the injection has rank
  $ sum_(i=1-R)^R r(U sect Z_0 (i))=R u+⟨1_U,Z_0⟩. $
  The same triangular left inverse gives
  $ err(f_x,S')>=⟨1_U,Z_0⟩ log abs(x)-2R log(1+2R). $
  Subtract the mean contribution $u av(Z_0)log abs(x)$ and sum over the $2S$ cuts of $Z$. Their centered covariances add to $cov(Z,Z_0)$. The two error terms per cut are at most $5R log(2R+1)$ together.
]

This lower bound uses rational incidences alone. Additional contact at a place can be significant when the integral geometry or the sizes of the coefficients make two distinct directions nearly coincide.

== A test by one subspace <sec-single-test>

#cor([A three-point bound for one question],key:"width-one-test")[
  Let $Z=1_U$, $S=1$, $u=r(U)$, $sigma=sqrt(u(1-u))$. Under the hypothesis on $M$ in #xr("test-old-output"),
  $ & -h_nu (U)+sum_v [1_U,Z_v]_(a_v)+arch_(c slash a)(1_U,Z_0;1,R) \
    & quad <= D_3+M(sigma_3+sigma)+sigma_3 sigma log c+61m^2 log(2m). $
  In particular put $E_v=[1_U,Z_v]_(a_v)-log a_v dot cov(1_U,Z_v)>=0$. Then
  $ & sum_v E_v - h_nu (U) \
    &quad <= D_3+M(sigma_3+sigma)+72m^2 log(2m) \
    &quad quad +(sigma_3 sigma-sum_v cov(1_U,Z_v))log c. $
]

#proof[
  Only the first coefficient can be constrained, so $omega=0$. Apply #xr("test-old-output"). Use #xr("arch-covariance") for the real term to complete $log a$ to $log c$. Replace $log b$ by $log c$ at a cost of at most $R log 2$, since $abs(cov(1_U,Z_1))<=sigma sd(Z_1)<=R$. As $2R+1<=2m$, this gives the asserted constant.
]

The last coefficient is nonnegative. In fact #xr("sum-support") at the fixed fiber gives
$ sum_v cov(1_U,Z_v)<=cov(1_U,Y_3)<=sigma sigma_3. $
If both inequalities are equalities and the input flags are fixed, all dependence on $log c$ disappears from the upper bound on excess finite contact. This is one reason to use the actual slope law of the three-point system in place of the sum of the norms of its inputs.

#ex([Alignment on a common chain])[
  Suppose the three flags are positive multiples of the same $1_U$, with integral weights. Their solution has weight the sum on $U$ and zero on the quotient. Both inequalities are equalities. At each prime every contact is already equal to its generic covariance term by #xr("rays") and the common chain. The excess terms vanish identically.
]

#problems[
#exercise([The direction of a contact])[
  Explain why #xr("test-old-output") retains $[Y_3,Z]_(a+c)$ in that order. Construct two one-step flags with different positive jump sizes for which reversal of the arguments changes the bracket.
]

#exercise([A criterion for equality])[
  Assume $0<u<1$ and $sigma_3>0$. Show that the last Cauchy–Schwarz inequality is an equality precisely when $Y_3^circ$ is a positive multiple of $1_U-u$. Interpret equality in the first inequality in terms of the degree of the constant test.
]
]
