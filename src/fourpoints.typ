#import "style.typ": *
#let err=math.op("E")
#let cost=$cal(R)$
#let arch=math.op("A")
#let sd=math.op("sd")
#let rel=math.op("rel")

= The four-point inequality <ch-fourpoints>

#intro[Take the three fixed points $0,1,infinity$ and add the variable point $a slash c$. The primes dividing $a,b,c$ are precisely the primes where the new point meets one of the old ones. We compare the cost of the new condition at those primes with the height of evaluation at $-1$. The coefficient of $log c$ coming from the means cancels. What survives includes a product of standard deviations.]

== A finite-place calculation <sec-taylor-finite>

Use the setup of #xr("sec-four-setup") and #xr("sec-taylor-real"). Write
$ a_0=a, quad a_1=b, quad a_infinity=c, quad
  B=sum_(v in {0,1,infinity}) [Z,Z_v]_(a_v). $
Let $nu$ have support away from the prime divisors of $a b c (a+c)$. Recall $G(s,y)=T s+y$ on $A ⊕ U$. Write $I^nu (G)$ for its modified index. We first give a length estimate which works even when the relevant local point has both positive and negative directions.

#lem([The degree on the remaining quotient],key:"degree-quotient")[
  For a bounded local point $N$ and a pure representative $P$,
  $ rel(O,N+P)>=ell_P (N)-ell(N). $
]

#proof[
  Choose $d>=0$ with $O_(-d)<=N<=O_d$. Enlarge $P$ to $P[d]$ in the second argument, which can only decrease the directed length. Then
  $ rel(O,N+P[d])&=rel(O+P[d],N+P[d]) \
     &>=ell(O+P[d])-ell(N+P[d]). $
  The first degree is $d r(P)$. For the second add to $ell(N)$ the length of $P[d]$ over $P[d] sect N$, which is $d r(P)-ell_P (N)$ by #xr("sec-sub-deg").
]

#thm([The new index at the finite places],key:"four-finite")[
  Put $K_v=(R-mu_v)w$ and recall $omega=sum_j j w_j$. Then
  $ I^nu (G)>= B+(K_0-omega)log a+(K_1-omega)log b+K_infinity log c. $
]

#proof[
  At $p ∣ a_v$ put $t=v_p (a_v)$, $N=L_p (t Z_v)$ and abbreviate $P_p (U_j)$ to $P_j$. The three integers are pairwise coprime, so $v$ is unique. Let $d_j=j$ for the marks zero and one, and $d_j=0$ at infinity. We claim that
  $ T_j P_p (A) <= N_j:=N[-t(R-d_j)]. $

  Use the unimodular frames with rows $(X,Y)$, $(Y-X,-X)$ and $(Y,-X)$ respectively. The expansion in the chosen frame is integral on $P_p (A)$ and the coefficient of index $i$ lies in $P_p (Z_v (R-i))$. For the first two frames the factor $u_v (a+z,c)^i$ is $(a+z)^i$ or $(b-z)^i$. In the coefficient of $z^j$ it contributes divisibility by $a_v^(max(i-j,0))$, even after multiplication by the remaining integral factor. At infinity $u_infinity (a+z,c)^i=c^i$, so no power is lost. By the formula for $N$ in #xr("sec-ray-map") these divisibilities give the asserted containment, including $i>=2R$.

  The image of $G$ is full generically. Its integral image lies in the direct sum of $N_j+P_j$ and the modification is trivial here. Apply #xr("degree-quotient") in each coordinate to get
  $ I_p (G,A ⊕ U) >= & sum_j (ell_(P_j) (N_j)-ell(N_j)) \
     = & sum_j ell_(P_j) (N[-t mu_v])
          + t sum_j w_j (R-d_j-mu_v). $
  The first sum is $b_Z (L_p (t Z_v))$ by #xr("flag-degree"), since the shifted point has degree zero. Now multiply by $log p$ and sum at the three disjoint sets of primes. All omitted modified indices are nonnegative.
]

The missing $omega$ in the last term of the theorem is useful. Its absence comes from taking every Taylor coefficient in the same direction, with the second homogeneous coordinate held fixed.

== Cancellation at the new point <sec-four-cancel>

Put $mu=mu_0+mu_1+mu_infinity+eta$, $l=log c$, $delta=log(c slash b)$ and $L_0=log(2m)$. Thus $0<=delta<=log 2$. Write $Y$ for the output filtration of the four-point system at $(1:-1)$, which is unmarked. It has mean $mu$. Define
$ D_3=sum_(v in {0,1,infinity}) D_nu (Z_v), quad
  A_infinity=arch_(c slash a)(Z,Z_0;S,R). $

#prop([Upper bound on the last section space],key:"four-upper")[
  One has
  $ h_nu (A') <= & D_3+D_nu (Z)-B-A_infinity \
                 & +((m+mu)w+w(w-1)+omega)l+44m^2 L_0. $
]

#proof[
  Apply #xr("section-height") to the *three* original marks at index $e=2m$, using the frames above with entries bounded by one. The jet map is onto, so
  $ h_nu (A)<=D_3+6R((2m-1)log 2+log(2m+2))<=D_3+8m^2 L_0. $
  Substitute this and #xr("four-real") and #xr("four-finite") in #xr("four-constraint"). In the index write $log a=l-lambda$, $log b=l-delta$. The entire coefficient of $lambda$ cancels. The remaining term $(K_1-omega)delta$ is at most $4R S log 2$.

  The coefficient of $l$ left over is
  $ &(e-1)w-omega-(K_0+K_1+K_infinity-2omega) \
    &quad =(2m-1-3R+mu-eta)w+omega \
    &quad =(m+mu)w+w(w-1)+omega, $
  using $S-eta=w$. Combine the errors.
]

#prop([Lower bound from the fixed fiber],key:"four-lower")[
  At the same time,
  $ h_nu (A') >= & D_nu (Y)+(m+mu)w l \
       &-sd(Y) sd(Z) l-15m^2 L_0. $
]

#proof[
  Complete the new row $c X-a Y$ to a unimodular frame by coprimality. The rational section spaces do not depend on the second row. Evaluate at $(1:-1)$, of height zero, where the new row has value $a+c$. Apply #xr("disjoint-contact") with primes dividing $a+c$ assigned to the new mark and no other primes assigned. No bound on the entries of the new frame is needed for this estimate. It gives
  $ h_nu (A') >= D_nu (Y)+(m+mu)w log(a+c)
                 -[Y,Z]_(a+c)-14m^2 L_0. $
  Now $l<= log(a+c)<=l+log 2$. Use $m+mu>=0$, $w>=0$ and #xr("integer-contact") with $sd(Y)sd(Z)<=m S$.
]

#thm([Four points],key:"four-points")[
  For the indicated inputs and modification,
  $ & -D_nu (Z)+[Z,Z_0]_a+[Z,Z_1]_b+[Z,Z_infinity]_c
      +arch_(c slash a)(Z,Z_0;S,R) \
    & quad <= D_3-D_nu (Y)
      +(sd(Z)sd(Y)+w(w-1)+omega)log c+60m^2 log(2m). $
  In particular the term $w(w-1)+omega$ can be replaced by $6S^2$.
]

#proof[
  Compare #xr("four-upper") with #xr("four-lower"). The term $(m+mu)w l$ cancels. Use $0<=w<=2S$ and $0<=omega<=S(2S-1)$.
]

The error multiplying $log c$ depends quadratically on the new radius. For fixed input data and $c$ large, the last logarithmic error in $m$ is of a different kind. Keeping these two terms separate permits a later choice of a small relative size for the new mark.

#ex([A new condition of width one])[
  Suppose $S=1$ and $Z$ has weights zero and one with mass $u$ on the latter. Then $w=1-u$ and $omega=0$. The exact coefficient beyond the product of standard deviations is $-u(1-u)$. Thus using only the radius in this example loses a whole variance term, including its sign.
]

#source[Compare #raw("M27654.w851229") and #raw("M93352.w903679") of project 11 for the finite estimate, #raw("M93352.v746011") for the variable condition and #raw("M89657.v834982") for the fixed fiber. The conclusion #raw("M69642.w246758") assembled in #raw("M29215.w340071") uses $9S^2 log c+C m^3 log(2m)$ in place of our two error terms. The calculation here retains the extra divisibility at infinity and uses #xr("constraint-limit") for the real estimate.]

#problems[
#exercise([A constant fourth flag])[
  Let the new mark have scalar weight $S$. Determine $A'$, $Y$ and the contact terms. Identify the possible real error from representing a scalar filtration with a fixed radius.
]

#exercise([The exact variance term])[
  Express $w(w-1)+omega$ in terms of $w$ and $sd(Z)^2$. Determine when it is negative for $S=1$. Investigate how the estimate changes if the top weight of $Z$ is strictly smaller than $S$.
]
]
