#import "style.typ": *

= Two rounds of equations <ch-certificate>

#intro[The Wronskian argument over a function field uses separability to guarantee that the auxiliary form is nonzero. In arithmetic the problem is more delicate. The form is chosen after the prime, and a nonzero polynomial may vanish at our point. We will use a second round of equations to force the vanishing of a *specified* monomial in two marked coordinates. We can arrange beforehand that this monomial is a unit.]

== Equations for the three collisions <sec-collision-equations>

Let $m,D,i,N$ be positive integers with $2D<=N$, satisfying the hypothesis of #xr("section-count") for $q=3$ and some $T>0$. Fix another integer $r>=1$. Put
$ n=m+1, quad P=p^m, quad kappa=kappa(2,m,N) $
as in #xr("elimination"), and choose a cutoff
$ k >= (r+2)^3 (N+1)+4 kappa+2. $
Throughout the chapter $p>k$ is any prime, and all jet polynomials have coefficients in $K=Fbar _p$. In particular all $1<=e<=r$ are prime to $p$.

The ordinary coordinates of our affine space are
$ A,B, quad W_v, quad U_(v e) quad
  (v=0,1,2, quad 1<=e<=r). $
Write $C=A+B$ and $(L_0,L_1,L_2)=(A,B,C)$. There are three equations
$ rho_v=L_v-W_v product_(e=1)^r U_(v e)^e. $
They exhibit the multiplicities of the three collisions, allowing a residual factor $W_v$. A point on these equations need not have the $U_(v e)$ coprime. That extra condition will be imposed only at the chosen integer point.

Give the coordinates weights $tau_l in [0,1 slash 4]$. Use the following data in #xr("null-spaces").
+ In round zero use the $3r$ polynomials $U_(v e)$, each with exponent
  $ G_e=max(0,(e-1)D-4n^2 e). $
  Take $gamma_0=D(tau_A+tau_B)+(N-2D) slash 4$.
+ In round one use $B,C$, each with exponent $3 kappa+2$, and take $gamma_1=(2 kappa+1) slash 2$.

Padding as in #xr("sec-null") has no effect on the intersection inside $L_k$. As before, in jet formulas a capital letter denotes the corresponding Witt vector, and a subscript digit denotes an ordinary polynomial coordinate.

#thm([A prescribed polynomial in the second space],key:"abc-certificate")[
  With these choices one has
  $ ((B C)^(2 kappa+1))^sharp in cal(N)_2. $
  This is an identity of membership in a space of polynomials. It holds independently of the existence of an integral point with any specified coprimality properties.
]

== The first round <sec-round-zero>

Choose a nonzero section $Q in cal(V)_m (N,D,i)$ in the three marked frames, by #xr("section-count"). Every monomial of $Q$ has partial normalized weights in $A,B$ at most $N-D$. Take any
$ F=D_I Q, quad |I|_w<=4m+3. $

#lem([Height cutoff],key:"first-height-cut")[
  $F in L_k sect P_(tau,<=gamma_0)$.
]

#proof[
  By #xr("witt-contact") every monomial has partial normalized weights $x,y<=N-D$ with $x+y<=N$. If $tau_A>=tau_B$, then
  $ tau_A x+tau_B y
    &<= (tau_A-tau_B)(N-D)+tau_B N \
    &= D(tau_A+tau_B)+tau_A (N-2D) <= gamma_0. $
  Interchange the coordinates in the other case. Also $N<=k$.
]

To check the other conditions fix $v,e$ and write
$ Y=U_(v e), quad Z=W_v product_(a!=e) U_(v a)^a, quad S=Y^e Z. $
Use the following three pairs, with $A,B$ on the right free coordinates. They are the three frames of #xr("sec-ramified-contact") evaluated at the factored form.
$ b_0=(S,B), quad b_1=(A,S), quad b_2=(S-B,B). $
In the first and last case add the Witt equation error $r_v=rho_v (A,B,W,U)$ to the first entry of $b_v$. In the middle case add it to the second. This recovers $(A,B)$ exactly, as a pair of Witt vectors. Denote the entry being changed by $l$.

#lem([Divisibility with an equation error],key:"round-zero-membership")[
  $ F in (⟨ (U_(v e)^sharp)^(G_e) ⟩ + cal(R)_k) L_k. $
]

#proof[
  Expand by Witt translation in the indicated entry,
  $ F(A,B)=sum_J (D_(l,J) F)(b_v) r_v^J. $
  Here $r_v^J$ means the monomial in the digits of the error, and $D_(l,J)$ has increments only in entry $l$. By weight homogeneity of translation all nonzero terms have $|J|_w<=N$. The coordinates of $b_v$ come from ordinary polynomials of degrees at most
  $ d_r=1+sum_(a=1)^r a <= r^2+1. $
  By #xr("jet-homogeneous") each coefficient after substitution has weight at most $d_r (N-|J|_w)$, and the entire term has weight at most $d_r N<=k$.

  For $|J|_w>=1$ the error monomial is in $cal(R)_k$. The coefficient fits the multiplier cutoff. For $|J|_w<1$, #xr("derivative-iteration") expresses $D_(l,J)D_I Q$ by derivatives of weight at most $4m+4$. By #xr("loss-contact") the contact along $Y_0=0$ before specializing $Z$ is at least
  $ (e-1)D-(e+m)(4m+4)>=(e-1)D-4n^2 e. $
  The last step uses $e+m<=e n$. Specialization of $Z$ and the other frame coordinate preserves polynomial divisibility. Consequently the coefficient is divisible by $Y_0^(P G_e)=(U_(v e)^sharp)^(G_e)$. This is automatic if $G_e=0$. After division the whole term has weight at most $k$, so the multiplier again belongs to $L_k$.
]

#cor([First-round equations],key:"first-round")[
  Every $D_I Q$ of order $|I|_w<=4m+3$ lies in $cal(N)_1$. Consequently there is a nonzero homogeneous polynomial $H$ in $A,B$ of ordinary degree $delta<=kappa$ such that
  $ H^sharp in cal(N)_1 L_delta. $
]

#proof[
  The two lemmas give exactly the defining intersection. Now use #xr("elimination") with two vectors and #xr("homogeneous-multipliers"), embedding all polynomials in the larger coordinate ring.
]

#source[The source first packages the differentiated contact estimates in #raw("M01690.w530030") and #raw("M41697.w096497"). The deduction of the ordinary homogeneous polynomial appears in #raw("M58921.w473868"). The Taylor expansion and first-round membership are #raw("M12917.w591879") and #raw("M10113.w441499"). The direct estimate above retains the sharper loss $e+m$ and uses the combined degree $d_r$ of the factored coordinate.]

== The second round <sec-round-one>

We need a fact about two different affine charts of a projective line. The polynomial $H$ may be quite arbitrary and may even vanish on one of the coordinate axes.

#lem([Two truncated inverses],key:"two-inverses")[
  Write $a=2 kappa+1$, $b=3 kappa+2$. If $H$ is a nonzero homogeneous form of degree $delta<=kappa$ in the independent linear coordinates $B,C$, then
  $ (B C)^a=H V_B+B^b R_B=H V_C+C^b R_C $
  for forms $V_B,V_C$ of degree $2a-delta$ and $R_B,R_C$ of degree $2a-b$, allowing zero forms.
]

#proof[
  On $C=1$ write $H(t,1)=t^l u(t)$ with $u(0)!=0$ and $l<=delta<=a$. In $K[t] slash (t^b)$ choose the representative $v(t)$ of $t^(a-l) u(t)^(-1)$ of degree below $b$. We have $H(t,1)v(t)=t^a$ modulo $t^b$. Since
  $ b-1<=2a-delta, $
  homogenize $v$ to degree $2a-delta$ using $C$. The difference $(B C)^a-H V_B$ is homogeneous of degree $2a$ and divisible by $B^b$. The same construction on $B=1$ gives the other identity.
]

#proof(what:[Proof of #xr("abc-certificate")])[
  Use $H$ of #xr("first-round") written in the independent variables $B,C$ by $A=C-B$. Apply the sharp substitution to #xr("two-inverses"). Since
  $ H^sharp V_B^sharp in cal(N)_1 L_delta L_(2a-delta)
      subset.eq cal(N)_1 L_(2a), $
  and $2a=4 kappa+2<=k$, the first expression puts $((B C)^a)^sharp$ in $M_(1,B)$. The second puts it in $M_(1,C)$. This uses $2a-b<=k$ for the remaining multipliers.

  The target itself has ordinary jet weight $2a$ and $tau$-weight at most $2a slash 4=gamma_1$. It lies in the required intersection for $cal(N)_2$.
]

#cor([The consequence at a point],key:"certificate-evaluation")[
  If the data satisfy #xr("global-vanishing") at an integer point with $B C!=0$ there, and the logarithmic size of that value of $B C$ is at most $k J$, then these hypotheses are inconsistent.
]

#proof[
  Take $M$ to be the value of $B C$. At the prime supplied by #xr("global-vanishing") every member of $cal(N)_2$ vanishes. By #xr("abc-certificate") this includes a polynomial whose value is $M^(2 kappa+1) mod p$. The prime was required to avoid $M$.
]

#source[The two-round data and target are #raw("M41697.v748800"), #raw("v485645"), #raw("v495401"), #raw("w911179") and #raw("w747859") in project 11. See #raw("M34862.w483675") for the last implication. The proof of membership here is local. Only #xr("certificate-evaluation") in this chapter uses the global vanishing input.]

#problems[
#exercise([The truncated inverse])[
  Take $kappa=2$ and $H=B(C-B)$. Write down the two inverses and identify the largest power of $B$ dividing the first error. Does the calculation work in characteristic two?
]

#exercise([Reducing the slack])[
  Find the largest $b$ for which the proof of #xr("two-inverses") works for all $delta<=kappa$ with the same $a$. Determine how much this changes the second height margin.
]

#exercise([Choice of a chart])[
  Replace $B,C$ by any two independent linear forms. Prove the polynomial identity in the new coordinates. Which parts of the arithmetic argument depend on choosing two *large* values?
]
]
