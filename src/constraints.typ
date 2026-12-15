#import "style.typ": *
#let err=math.op("E")
#let cost=$cal(R)$
#let arch=math.op("A")

= The cost of imposing a jet condition <ch-constraints>

#intro[We have evaluated a family in a variable fiber. There is a second way to bring the same point into the problem. Impose a new condition there and evaluate the new family in a fixed fiber. The two procedures are linked by a calculation with the height of an inverse image.]

== The cost of a constraint <sec-constraint>

Let $T$ be a rational matrix on a finite rational subspace $A subset.eq W^e$, with $T A=W^n$. Given $U subset.eq W^n$ put
$ A_U=A sect T^(-1) U, quad
   cost(T,A;U)=err(T,A)-err(T,A_U). $
For $q in QQ^times$ put $G_q (s,y)=T s+q y$ on $A ⊕ U$. We use $G=G_1$.

#prop([A global identity and a real limit],key:"constraint-limit")[
  For $T$ integral and every modification $nu$,
  $ h_nu (A_U)=h_nu (A)+h_nu (U)+cost(T,A;U)-I^nu (G,A ⊕ U). $
  For $T$ rational one always has
  $ cost(T,A;U)=lim_(q arrow.r infinity)
     (err(G_q,A ⊕ U)-r(U)log q), $
  where $q$ may run through positive integers.
]

#proof[
  By #xr("extra-row"), writing $K_q$ for the kernel of $G_q$ on $A ⊕ U$ and $pi$ for first projection,
  $ cost(T,A;U)=err(G_q,A ⊕ U)-r(U)log abs(q)+err(pi,K_q). $
  The last term tends to zero by the bound in that proposition. When $q=1$ and $T$ is integral, $pi$ on $K_1$ has integral inverse $s |-> (s,-T s)$ on $A_U$. Both modified indices vanish by the chain rule. Since the height of $W^n$ is zero, expansion of the two discrepancies gives the identity.
]

The limit allows a comparison of several simultaneous conditions with separate one-row calculations. It avoids a choice of complements of their kernels.

#thm([Factoring the individual rows],key:"rows-separately")[
  Suppose $U=⨁_(j=0)^(n-1) U_j$ and the rows of $T$ on $A$ factor as
  $ T_j=b_j f alpha_j, quad alpha_j A subset.eq S subset.eq W^d, quad f S=W, $
  with $b_j in QQ^times$ and the entries of each rational matrix $alpha_j$ of absolute value at most one. Write $w_j=1-r(U_j)$ and $e_f (U_j)=err(f,S sect f^(-1) U_j)$. For $e>=1$,
  $ cost(T,A;U) <= & sum_j (w_j log abs(b_j)+err(f,S)-e_f (U_j)) \
                    &+n(d+1)log(2+e). $
]

#proof[
  Map $A ⊕ U$ into $⨁_j (S ⊕ U_j)$ by sending $(s,y)$ to the list $(alpha_j s,y_j)$. All row sums are at most $e$. The direct sum of rows $(b_j f,q)$ after this map is $G_q$. Both outputs are full, so #xr("map-comparison") applies with the stated error, independently of $q$.

  Subtract $r(U)log q=sum_j r(U_j)log q$ and take the limit. By additivity and #xr("constraint-limit") the result on each separate summand is $cost(b_j f,S;U_j)$. Scaling the two discrepancies adds $(1-r(U_j))log abs(b_j)$ to their difference.
]

== The fourth point <sec-four-setup>

Take integers $1<=a<=b$ with $gcd(a,b)=1$ and put $c=a+b$. On the line mark $0,1,infinity$ by the rows $X,Y-X,Y$ and use the flags $Z_0,Z_1,Z_infinity$ of common radius $R>=1$. Add the mark $(a:c)$ by the row $c X-a Y$ with flag $Z$ of radius $S>=1$. All flags have integral weights and finite rational cuts. The symbol $S$ will now denote the new radius.

Use the same number of coefficients for the two systems. Put
$ m=3R+S, quad e=2m, quad n=2S, quad
   A=A_e^((3)), quad A'=A_e^((4)), $
where the superscript records the number of marks. These are spaces of numerators of degree $e-1$. Define the Taylor map by
$ T_j s=[z^j]s(a+z,c), quad 0<=j<n, quad
   U_j=Z(S-j), quad U=⨁_(j=0)^(n-1) U_j. $
Here $[z^j]$ means extraction of a coefficient. The Taylor map is integral.

#prop([The last condition],key:"four-constraint")[
  One has $T A=W^n$ and $A'=A_U$. In particular
  $ h_nu (A')=h_nu (A)+D_nu (Z)+cost(T,A;U)-I^nu (G,A ⊕ U). $
]

#proof[
  In the local frame along $(a+z,c)$, the form $c X-a Y$ equals $c z$. This choice differs from the other local frames by a change of parameter with nonzero linear coefficient and multiplication by a unit. Both preserve the nested coefficient conditions. This gives $A'=A_U$. At degree $e-1$ we may prescribe arbitrary jets of lengths $2R,2R,2R,2S$ simultaneously by #xr("ranked-rr"). Use zero jets at the first three marks to see that $T A=W^n$. Finally $h_nu (U)=D_nu (Z)$ and #xr("constraint-limit") applies.
]

== The Taylor map at the real place <sec-taylor-real>

Put $x=c slash a$, $lambda=log x$, $l=log c$, $mu_v=av(Z_v)$ and $eta=av(Z)$. The rank losses through the new point will occur in two combinations,
$ w=sum_j w_j=S-eta, quad omega=sum_j j w_j, quad w_j=1-r(U_j). $
Indeed $w_j$ is the probability that the nonnegative integer random variable $xi=S-z$ exceeds $j$, with $z$ distributed according to the law of $Z$. In particular
$ w=bb(E) xi, quad omega=bb(E) (xi(xi-1) slash 2), quad
       0<=omega<=S(2S-1). $

#lem([Factoring Taylor coefficients],key:"four-taylor")[
  On $A$ one has $T_j=b_j f_x alpha_j$ with
  $ b_j=2^e c^(e-1-j) x^(j-R), quad
     alpha_j A subset.eq S(Z_0,R). $
  Here $S(Z_0,R)$ is the Laurent domain of #xr("sec-laurent"), and all entries of $alpha_j$ are of absolute value at most one.
]

#proof[
  For $s=sum_i s_i X^i Y^(e-1-i)$ the coefficient in question is
  $ T_j s=sum_(i>=j) binom(i,j) a^(i-j) c^(e-1-i) s_i. $
  For $i>=j$ put the contribution of $s_i$ into Laurent position $R-min(i,2R)$ with multiplier
  $ 2^(-e) binom(i,j) x^(-max(i-2R,0)). $
  Add contributions in the same position. This is $alpha_j$. Each multiplier has absolute value at most one, and $s_i in Z_0 (R-i)$ by the condition at zero. Positions with $i>=2R$ are unrestricted. Multiplying by $b_j$ and the Laurent power gives precisely the coefficient in the Taylor formula.
]

#thm([The real cost of a new mark],key:"four-real")[
  Write $A_infinity=arch_x (Z,Z_0;S,R)$ and $L_0=log(2m)$. Then
  $ cost(T,A;U) <= & ((e-1)w-omega)l-((R-mu_0)w-omega)lambda \
                   & - A_infinity+32m^2 L_0. $
]

#proof[
  Apply #xr("rows-separately") with $d=2R+1$ and the factorization just proved. By #xr("laurent-mean"),
  $ sum_j (err(f_x,S(Z_0,R))-e_x (U_j;Z_0,R))
     <= w mu_0 lambda-A_infinity+n(2R+1)log 3. $
  Indeed the $U_j$ list exactly the cuts in the definition of $A_infinity$. Add the terms $w_j log b_j$ and collect coefficients. The errors are bounded by
  $ e w log 2+n(2R+1)log 3+n(2R+2)log(2+e)<=32m^2 L_0, $
  using $e=2m$, $w<=n<=2m$, $m>=4$ and $log(2+e)<=2L_0$.
]

#source[For the Taylor map compare #raw("M57646.v393700") and #raw("w154964") of project 11. Its restriction to the three-point section space is used in #raw("M93352.w706136") and #raw("w069986"). The real factorization corresponds to #raw("M94683.w133260") and #raw("w209381"). The limit in #xr("constraint-limit") removes the need to choose a particular auxiliary scalar.]

#problems[
#exercise([Scalar invariance of the constraint])[
  Multiply $T$ by a positive integer $d$ in #xr("constraint-limit"). Compute the change of the real term. Explain the compensating change in the modified index, even when some primes dividing $d$ belong to the support of the modification.
]

#exercise([The first moment of the missing coefficients])[
  Express $2omega$ in terms of $w$ and the variance of $Z$. For fixed $w$ determine its maximum among laws supported on the given integers.
]
]
