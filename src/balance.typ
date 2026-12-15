#import "style.typ": *
#let budget=$cal(B)$
#let arch=math.op("A")
#let sd=math.op("sd")

= Contact and the variance of a fiber <ch-balance>

#intro[The indices left in the evaluation formula count a finite-place cost. When an evaluation point approaches a mark, the jet conditions at this mark force extra divisibility. We will express that cost in terms of the local geometry of filtrations. The product formula then changes the second moment in the real estimate into a variance.]

== A local lower bound <sec-contact-index>

Retain the unmarked point $P=(a:b)$, output $Y$ and indices of #xr("sec-eval-height"). For each mark and prime put
$ a_v=u_v (P), quad t_(p v)=v_p (a_v), quad mu_v=av(Z_v), quad
    c_v=(m+mu)(R_v-mu_v). $
All the $a_v$ are nonzero integers. Write
$ B_(p v)=b_Y (L_p (t_(p v) Z_v)), quad C_(p v)=t_(p v) c_v-B_(p v). $
Since $b_Y=beta_(Y^circ)$ is invariant under scalar translation of its lattice argument, the sum of $B_(p v) log p$ over $p$ is $[Y,Z_v]_(a_v)$ from #xr("integer-contact").

#prop([The divisibility forced by one mark],key:"contact-index")[
  At each prime and for each mark,
  $ 0<=C_(p v)<=4m R_v t_(p v). $
  If $p$ lies outside the support of $nu$ then
  $ C_(p v)<=tau_p^nu (P). $
]

#proof[
  Fix $p,v$, abbreviate $t=t_(p v)$, $R=R_v$ and $N=L_p (t Z_v)$. For an output cut $U_e$ put $d_e=ell_(P_p (U_e)) (N)$. Applying #xr("flag-degree") to $Y$ with bottom level $-m$ gives
  $ sum_(e=1)^(2m) d_e
    =beta_Y (N)+m ell(N)=B_(p v)+(m+mu)t mu_v. $
  As $sum_e q_e=m+mu$, we obtain
  $ C_(p v)=sum_(e=1)^(2m) (t R q_e-d_e). $
  The inclusions $O_(-t R)<=N<=O_(t R)$ put each summand between zero and $2t R q_e$. This proves the first pair of bounds.

  Consider $g_e P_p (A_e)$, the integral image of evaluation. In the frame at the mark the coefficient maps are integral. For $j<2R$ their images are in the pure representatives of $Z_v (R-j)$ since this holds generically. Evaluation multiplies the coefficient of index $j$ by $a_v^j w_v (P)^(e-1-j)$. This moves its integral profile down by at least $t j$, or kills it. Hence
  $ g_e P_p (A_e)<=N[-t R]. $
  Indeed this last profile is the sum of $P_p (Z_v (R-j))[-t j]$ for $0<=j<=2R$, and the last summand contains every term with $j>=2R$. This reasoning includes $t=0$.

  The image is also in $P_p (U_e)$. Within that pure space the intersection with $N[-t R]$ has degree $d_e-t R q_e$ relative to the standard model by #xr("sec-sub-deg"). Thus $I_p (g_e,A_e)>=t R q_e-d_e$. Sum and use $I_p^nu=I_p$ off the support.
]

This estimate requires no separation of the marks after reduction. If several marks approach the same point one needs to decide how much of the index can be used for each.

== Selecting disjoint sets of primes <sec-disjoint-contact>

Let $T_v$ be disjoint finite sets of primes outside the support of $nu$. For a nonempty family of marks we have the following two choices of real data.

+ In the ordinary estimate put $lambda_v=0$ at every mark and $A=0$.
+ If $g_(v_0)$ is the identity frame and $abs(a)<abs(b)$, put $x=b slash a$, $lambda_(v_0)=log abs(x)$, $lambda_v=0$ otherwise and $A=arch_x (Y,Z_(v_0);m,R_(v_0))$.

The letter $g$ with a mark as subscript here denotes a frame. The evaluation rows in #xr("sec-eval-height") are indexed instead by the twist.

#thm([Contact on disjoint sets],key:"disjoint-contact")[
  In either case
  $ &-h_nu (A_(2m))+l (norm(Y)^2-m^2) \
    &quad +sum_v c_v (lambda_v +sum_(p in T_v) t_(p v) log p)-14m^2 log(2m) \
    &<= A+sum_v sum_(p in T_v) B_(p v) log p - D_nu (Y). $
]

#proof[
  By #xr("contact-index"),
  $ sum_v sum_(p in T_v) C_(p v) log p <=tau^nu (P). $
  Disjointness permits the use of each index once. Insert this in #xr("eval-basic") or #xr("eval-arch") and transpose terms.
]

Keeping the actual final section height will be useful when imposing a further condition on sections. To replace this height by the original inputs we can use #xr("section-height").

#lem([Cost of overlaps],key:"contact-overlap")[
  Suppose no prime in the support of $nu$ divides any $a_v$. Put $R_* = max_v R_v$ and $d_(v w)=det(u_v,u_w)$ for the determinant of two first rows. Then
  $ sum_v sum_p C_(p v) log p
      <=tau^nu (P)+4m R_* sum_(v<w) log abs(d_(v w)). $
]

#proof[
  At a prime dividing some $a_v$ select a mark with maximal $t_(p v)$. Charge its contribution to the index. Each omitted valuation is the minimum of its own valuation and the selected valuation. Thus the sum omitted at $p$ is at most
  $ sum_(v<w) min(t_(p v),t_(p w)) <= sum_(v<w) v_p (d_(v w)). $
  For the second inequality multiply the vector $(a_v,a_w)$ by the adjugate of the two-row matrix. Both $d_(v w) a$ and $d_(v w) b$ have at least the minimum valuation, and one coordinate of $P$ is a unit. All determinants are nonzero. Apply the upper bound of #xr("contact-index") to omitted terms and sum over primes.
]

== The variance estimate <sec-fiber-variance>

Write $sd(X)=norm(X^circ)$ and
$ eta_v=max(l-log abs(a_v)-lambda_v,0). $
In the second choice above $eta_(v_0)=0$ exactly. It is here that the real contribution saves a potentially large error.

#thm([Variance paid for by contact],key:"contact-balance")[
  Under the hypothesis of #xr("contact-overlap") we have
  $ l sd(Y)^2 <= & budget_nu-D_nu (Y)+sum_v [Y,Z_v]_(a_v)+A \
                & +sum_v c_v eta_v +24 m^2 log(2H m) \
                & +4m R_* sum_(v<w) log abs(d_(v w)). $
  Also for each $v$,
  $ [Y,Z_v]_(a_v) <= l sd(Y) sd(Z_v)+m R_v log(2H). $
]

#proof[
  Insert #xr("contact-overlap") in the telescoped estimates and use
  $ sum_p C_(p v) log p=c_v log abs(a_v)-[Y,Z_v]_(a_v). $
  Bound the final section height by $budget_nu+10m^2 log(2H m)$. Because $c_v>=0$, we may substitute the lower bound $l-eta_v$ for $log abs(a_v)+lambda_v$ in the term charged to the left side. Its contribution to the coefficient of $l$ is
  $ sum_v c_v=(m+mu)(m-mu)=m^2-mu^2. $
  Adding $norm(Y)^2-m^2$ leaves the variance. For the second inequality apply #xr("integer-contact") with $abs(a_v)<=2H exp(l)$ and use $sd(Y)<=m$, $sd(Z_v)<=R_v$.
]

#cor([Uniform radii],key:"uniform-balance")[
  With $k$ marks of the same radius $R$ put
  $ E_0=28 k^3 R^2 log(2H)+28(k R)^2 log(2k R). $
  Then in either real convention
  $ l sd(Y)^2 <= & sum_v D_nu (Z_v)-D_nu (Y)+sum_v [Y,Z_v]_(a_v) \
                & +A+4k R^2 sum_v eta_v + E_0. $
  Each individual contact is at most $l sd(Y) sd(Z_v)+E_0$.
]

#proof[
  For $k R>=1$ substitute $m=k R$ and use $c_v<=4m R$, $abs(d_(v w))<=2H^2$. The sum of logarithms is at most $k^2 log(2H)$. For $k R=0$ the assertion with the zero convention reduces to scalar weights zero.
]

#ex([Where the variance comes from])[
  The coefficient $c_v$ has the form of the product of the means of two nonnegative variables, $m+Y$ and $R_v-Z_v$. If $t_(p v)=1$, the band formula on integral flags has equal lower and upper values after passage to the residue pairing whenever the two flags already have the same pair law before and after reduction. In that case $C_(p v)$ is the expectation of $(m+y)(R_v-z)$ under their pair law. The mean terms disappear globally, even at primes with more complicated incidence data.
]

#source[The quantities $B_(p v) log p$ and $[Y,Z_v]_(a_v)$ are #raw("M69642.w087282") and #raw("w464261") of project 11. The two choices in #xr("disjoint-contact") give #raw("M51952.w719626"). The two inequalities and the real refinement in #xr("uniform-balance") give #raw("M69642.w801447") with the error of #raw("w023137"). Compare #raw("M17863.w155730").]

#problems[
#exercise([Different radii])[
  In #xr("contact-overlap") replace the common $R_*$ in each summand by a bound involving only $R_v$ and $R_w$. Determine which value is available with the selection rule used in the proof.
]

#exercise([The three standard points])[
  Take first rows $X,Y-X,Y$ and evaluate at $(a:c)$ with $1<=a<=c-a$ and $gcd(a,c)=1$. Complete the rows by unimodular frames with entries bounded by one. Show that all overlap terms vanish, and in the refined estimate the sum of the remaining $eta_v$ is at most $log 2$.
]
]
