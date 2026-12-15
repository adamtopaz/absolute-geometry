#import "style.typ": *
#let gen=math.op("gen")

= The metric of moving filtrations <ch-jetmetric>

#intro[The jet term in the variational principle uses a different number of coefficients for each input. To compare two inputs we will measure both on one long jet. Most positions in that jet make exactly the same contribution. A quadratic metric inequality on this common space controls the change of the entire functional.]

== Generic distance and evaluation <sec-moving-metric>

For finite filtrations $F,G$ by test subbundles, define
$ ⟨F,G⟩_gen=lim_P ⟨F_P,G_P⟩, quad
   d_gen (F,G)=lim_P d(F_P,G_P), $
using the cofinite filter on $C(K)$. Here the subscript $gen$ records a limit of numerical data. These definitions require only the ranked geometry over $K$.

#prop([Generic distance],key:"generic-distance")[
  The limits exist and $d_gen$ is a metric. For every $P$,
  $ ⟨F_P,G_P⟩>=⟨F,G⟩_gen, quad d(F_P,G_P)<=d_gen (F,G). $
  The square of the generic distance is $norm(F)^2+norm(G)^2-2⟨F,G⟩_gen$.
]

#proof[
  Expand each weight as its minimum plus positive multiples of the indicators of its successive cuts. In the product the constant and single-indicator terms depend only on the individual laws. Each remaining term is a nonnegative multiple of a fiber intersection rank. Apply #xr("moving-excess") term by term. This also gives the formula for the distance. The triangle inequality passes to the limit. If the distance vanishes, the evaluations agree everywhere, so the subbundles agree as in #xr("bundle-maximum").
]

For this chapter fix $P$ and a parameter as in #xr("sec-sat-jets"). Write $J_n (B)$ for $J_(P,n)(B)$ and $J_n F$ for the filtration by these jets. The ambient rank in $W^n$ is $n$. We use total masses in the pairing and squared norm on this space.

#lem([Jets contract distance],key:"jet-contraction")[
  For every $n>=1$,
  $ r(J_n (B) sect J_n (B'))>=n r_min, quad
    d(J_n F,J_n G)<=sqrt(n) d_gen (F,G), $
  with $r_min$ as in #xr("moving-excess").
]

#proof[
  Put $D_f=Gamma_f (B) sect Gamma_f (B')$. Evaluation at $f$ distinct points shows
  $ r(Gamma_f (B)+Gamma_f (B'))<=f(r_B+r_(B')-r_min), $
  because each fiber sum has rank at most $r_B+r_(B')-r_min$. Thus
  $ r(D_f)>= f r_min-b(B)-b(B'). $
  For $f>=n$, restriction to length-$n$ jets has kernel $ell_P^n D_(f-n)$ by division. Its image lies in the intersection of the jet spaces. Iterating for $f=N n$ gives
  $ N n r_min-b(B)-b(B')<=N r(J_n (B) sect J_n (B')). $
  Divide by $N$ and let it increase. Each individual rank is multiplied by $n$ by #xr("fiber-jet-rank"). Expand the pairing as in #xr("generic-distance") to get the distance bound.
]

In particular $norm(J_n F)^2=n norm(F)^2$. There need be no equality in the distance estimate. Two moving lines agreeing to high order at $P$ will have indistinguishable jets at low precision.

== A long jet with a moving threshold <sec-long-jet>

For an integer-weighted filtration $Z$ on $W$, define on the $n$ coefficients
$ T_n (Z)= ⨁_(j=0)^(n-1) (Z+j). $
In this chapter $T_n$ with a filtration argument denotes a direct sum of translated filtrations. The index $j$ compensates for order of vanishing. Thus on coordinate $j$ the cut at level $a$ is $Z(a-j)$.

Write $l_P (B,Z)$ for the local contribution of #xr("sec-jet-reward") at $P$ with input $Z$. Write $L_P (F,Z)$ for its integral on the test filtration with the prescribed subtraction at negative levels.

#thm([The local term as a limit],key:"jet-limit")[
  For any such $Z$,
  $ L_P (F,Z)=lim_(n arrow.r infinity)
    frac(⟨J_n F,T_n (Z)⟩-⟨J_n F,T_n (0)⟩,n). $
]

#proof[
  First take $F=1_B$, the two-step filtration of weight one on $B$ and zero on the quotient. The numerator is the sum over integers $a$ of
  $ r(J_n (B) sect T_n (Z)(a))-r(J_n (B) sect T_n (0)(a)). $
  Indeed, for an integer weight $x$, summing $1_(x>=a)-1_(0>=a)$ over $a$ gives $x$. Apply this inside the respective pair laws.

  Choose $R$ bounding the absolute weights of $Z$, and $n>=2R$. For $R<=a<=n-R$ the coefficient conditions of the first cut are as follows. The first $a-R$ coefficients vanish. On the next $2R$ positions the conditions are $Z(R),Z(R-1),...,Z(1-R)$. The remaining $n-a-R$ coefficients are free.

  A jet of $B$ with its first $a-R$ coefficients zero is obtained by multiplying a shorter jet of $B$ by $t^(a-R)$. This follows from the subbundle condition, or by using a local splitting. Restriction of that shorter jet to its first $2R$ coefficients is onto $J_(2R)(B)$ and has kernel of rank $(n-a-R)r_B$. Thus the first rank equals
  $ (n-a-R)r_B+r(J_(2R)(B) sect L), $
  with $L=⨁_(j=0)^(2R-1) Z(R-j)$. The second rank is $(n-a)r_B$. The difference is exactly $l_P (B,Z)$.

  Outside the central range at most $4R+2$ terms can be nonzero. Each has absolute value at most $2R$, since the two conditions agree except in at most $2R$ coefficient positions and intersection contracts directed rank differences. Division by $n$ proves the formula for $1_B$.

  A constant test of weight $c$ contributes $c av(Z)$ after division. Both sides expand as the minimum weight of $F$ times $av(Z)$ plus the successive gaps of $F$ times the contributions of the corresponding indicator tests. This proves the assertion.
]

== A mixed Lipschitz estimate <sec-jet-lip>

#thm([Stability in both variables],key:"jet-lipschitz")[
  For integer-weighted $Z,Z'$ and arbitrary finite test filtrations $F,G$,
  $ abs(L_P (F,Z)-L_P (F,Z')-L_P (G,Z)+L_P (G,Z'))
        <=d_gen (F,G) d(Z,Z'). $
  Consequently
  $ abs(L_P (F,Z))<=norm(F) norm(Z). $
]

#proof[
  In a cone of filtrations the four-point inequality proved in #xr("busemann-estimates") gives
  $ abs(⟨A,X⟩-⟨A,Y⟩-⟨B,X⟩+⟨B,Y⟩)<=d(A,B)d(X,Y). $
  This follows by expanding the squares. Apply it to the four long jets. The first distance is bounded by #xr("jet-contraction"). The second is $sqrt(n)d(Z,Z')$ because the direct sums use the same coordinate shifts. Divide by $n$ and use #xr("jet-limit"). Taking $G$ and $Z'$ to be the zero filtrations gives the second assertion.
]

#cor([Stability of the slope filtration],key:"slope-lipschitz")[
  For two collections of inputs on the same marked line, let $H,H'$ be their saturated slope filtrations. Then
  $ d_gen (H,H')<=sum_v d(Z_v,Z'_v). $
  The same bound holds on every fiber. One can include a missing mark with zero input.
]

#proof[
  Take the cofinite limit of the inequality in #xr("bundle-maximum") with test $H'$ for the first collection and test $H$ for the second. Adding cancels both the quadratic terms on the left and the terms involving $b$. The result is
  $ d_gen (H,H')^2<=sum_v (L_(P_v)(H,Z_v)-L_(P_v)(H',Z_v)
       -L_(P_v)(H,Z'_v)+L_(P_v)(H',Z'_v)). $
  Bound each summand by #xr("jet-lipschitz") and divide in the case of positive distance. The fiber assertion follows from #xr("generic-distance"). Zero weight leaves the local module unchanged.
]

#cor([A bound for the motion],key:"motion-bound")[
  Put $a=sum_v norm(Z_v)$. Then
  $ norm(H)<=a, quad 0<=b(H)<=norm(H)(a-norm(H))<=a^2 slash 4. $
]

#proof[
  Use $Delta_E (H)=norm(H)^2$ from #xr("bundle-maximum") and bound each $L_(P_v)(H,Z_v)$ by #xr("jet-lipschitz"). The remaining assertions are scalar inequalities.
]

#source[The long-jet formula is #raw("M96835.v748064") in project 11. Compare #raw("M75561.w588048") for identification with the finite jet term, #raw("M74262.w169465") for the estimate in two variables and #raw("M07097.w223431") for the resulting distance bound. The proof here obtains the contraction of jets from two interpolation estimates on the projective line.]

#problems[
#exercise([A strict decrease on jets])[
  Take the subbundles given by two distinct maps $C arrow.r bb(P)^1$ with equal value at $P$, interpreted as lines in a trivial plane. Compute the rank of the intersection of their length-$n$ jets in terms of the local intersection multiplicity of the two graphs.
]

#exercise([Uniformity in the test])[
  In the proof of #xr("jet-limit"), bound the error in the normalized expression by $C(R+1)^2 slash n$ for indicator tests, with an absolute constant $C$. Deduce a bound for a general test in terms of its oscillation.
]
]
