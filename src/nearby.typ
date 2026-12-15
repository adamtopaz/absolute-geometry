#import "style.typ": *
#let rel=math.op("rel")
#let osc=math.op("osc")
#let budget=$cal(B)$

= Evaluating near an ordinary point <ch-nearby>

#intro[Suppose a rational point approaches zero $p$-adically and zero is an ordinary point of the marked line. We would like to test the nearby slope filtration against any additional local condition at zero. The test uses the entire jet of the moving subspace, including the terms invisible in its fiber. We will obtain one error for each prime, valid simultaneously for all the nearby points and all bounded tests.]

== A calculation in the truncated polynomial ring <sec-jet-index>

Write $o=(0:1)$ and $P=(u:1)$ with $u$ a nonzero integer. Assume both points are unmarked. Fix a prime $p$ and put $t=v_p (u)$. During the local calculation write $P_p (S)$ for the integral representative of a subspace and $O$ for the standard model in the relevant arity.

On $W^n$ let $T$ be multiplication by $X$ modulo $X^n$, shifting a coefficient one place toward higher degree and killing the last. Write $a_u$ for evaluation of the representative of degree less than $n$ at $u$. This is a linear map. For $n>=1$,
$ a_u ((T-u) s)=-u^n s_(n-1). $

#lem([A length on the quotient of two jet spaces],key:"nilpotent-index")[
  Suppose $J subset.eq H subset.eq W^n$ are finite rational questions stable under $T$. Write $M=P_p (H)$ and $M'=P_p (J)$. Then
  $ rel(M,(T-u)M+M')=t(r(H)-r(J)). $
]

#proof[
  The operator $T-u$ has a polynomial inverse in $T$ over $QQ$. It acts bijectively on each of the two subspaces. On $H$ its local index is $t r(H)$. To see this, factor out $-u$. All integer powers of $1-T slash u$ have a common denominator by nilpotence and the binomial formula. Their local indices are bounded below by #xr("index-multiplier"), and are integer multiples of one number by #xr("index-rational"). As the exponents run through all integers, this lower bound forces the number to be zero.

  The same calculation on $J$ gives $t r(J)$. Also $(T-u)M sect M'=(T-u)M'$. Indeed the inverse image of $J$ inside $H$ is exactly $J$, and the integral elements of $M$ lying there form $M'$ by purity. Now subtract the two lengths using modularity.
]

The formula may be read as a determinant calculation on $H slash J$. The argument uses no compatible choice of bases in the two spaces.

#lem([A loss at finite precision],key:"near-defect")[
  Put $M_z=ev_((z:1)) P_p (A_e)$ for $z=0,u$, with $e>=1$. The saturation of $M_z$ is the pure representative of $U_e ((z:1))$. For $n>=1$ one has
  $ iota_(n t)(M_u)<=n iota_t (M_0)<= n I_p (ev_o,A_e). $
]

#proof[
  Both profiles have rank $q_e$ by #xr("successive-eval"). Their images modulo $O_(-t)$ agree, since evaluation at $u$ and at zero differ by a row divisible by $u$. Hence $iota_t (M_u)=iota_t (M_0)$. The deficiency is concave from zero by #xr("convex-growth"), and bounded above by the total index by #xr("purity-criterion").
]

== One test on one cut <sec-near-cut>

Let $Z$ be a finite rational filtration with integral weights in $[d_0,d_1]$, where the endpoints are integers. Set $n=d_1-d_0$. For the moment take $n>=1$. Fix $1<=e<=2m$ and consider
$ H=J_(o,n)(B_e), quad
  J=H sect ⨁_(j=0)^(n-1) Z(d_1-j). $
Here $B_e$ is the saturated extension of #xr("ch-saturation") and the parameter is $X slash Y$. Both spaces are stable under $T$. For $H$ this is multiplication of germs by the parameter. For $J$ use also the nesting of the cuts. They are finite rational questions by #xr("remove-base") and #xr("sat-formula"). Their ranks satisfy
$ r(H)=n q_e, quad l_o (B_e,Z)=r(J)+d_0 q_e. $
For the second formula begin with a symmetric interval containing $[d_0,d_1]$ as in #xr("sec-jet-reward"). Remove the initial forced zeros by division by the parameter and the final unrestricted coefficients by truncation. Each unrestricted coefficient removed subtracts $q_e$ from the rank. This gives the displayed correction at the lower endpoint.

#prop([A local test by jets],key:"near-cut")[
  Write $U=U_e (P)$ and $N=L_p (t Z)$. Then
  $ ell_(P_p (U)) (N) >= t l_o (B_e,Z) - n I_p (ev_o,A_e). $
]

#proof[
  Set $N'=N[-t d_1]$. Thus $O_(-n t)<=N'<=O$. The profile $a_u P_p (J)$ is contained in $N'$, since each allowed coefficient at index $j$ is multiplied by $u^j$. Also $a_u (T-u)P_p (H)<=O_(-n t)$ by the last-coefficient formula. Therefore #xr("nilpotent-index") gives
  $ rel(a_u P_p (H),N')<=t(r(H)-r(J)). $
  Here $rel(D,E)$ is the length of $D$ over $D sect E$. All coefficients of a numerator from $A_e$ through order $n-1$, with zeros added if needed, give an element of $H$ because $A_e subset.eq Gamma_e (B_e)$. Truncation is integral. The remaining terms of the evaluation lie in $O_(-n t)$. Thus
  $ M_u<=a_u P_p (H)+O_(-n t). $

  Passing from $M_u$ to $P_p (U)$ costs at most $iota_(n t)(M_u)$ in relative length against $N'$. Indeed, after adjoining the floor $O_(-n t)$ to both profiles their length difference is this deficiency and $N'$ contains that floor. Consequently
  $ rel(P_p (U),N')<=n I_p (ev_o,A_e)+t(n q_e-r(J)) $
  by #xr("near-defect"). Since $N'<=O$, the left side equals $-ell_(P_p (U)) (N')$. Undoing the translation adds $t d_1 q_e$ to the induced degree, giving the claim.
]

For $n=0$ the test is scalar and the formula is immediate with equality. The proof shows that the only error needed for $n>=1$ is the actual deficiency at precision $n t$ of the nearby evaluation.

== Simultaneous variation at one prime <sec-nearby>

For a bounded filtration let $osc(Z)$ be the length of the smallest closed interval supporting its law. Recall the slope filtration $H_E$ by moving subspaces from #xr("sec-variational") and the jet pairing $L_o (H_E,Z)$ from #xr("long-real"). The subscript $o$ here denotes a point on the line. The subscript $p$ in $L_p (t Z)$ denotes the map to the local space at a prime.

#thm([Variation near zero],key:"nearby")[
  Suppose $o$ is unmarked. There are nonnegative numbers $tau_p$ with
  $ D(Y_o)+sum_p tau_p log p<=budget+10m^2 log(2H m) $
  such that for every $p$, every nonzero integer $u$ with $P=(u:1)$ unmarked and every bounded rational filtration $Z$,
  $ b_(Y_P)(L_p (t Z)) >=
     t (L_o (H_E,Z)-mu av(Z))-osc(Z) tau_p, quad t=v_p (u). $
  The bound extends to bounded filtrations in the completed rational geometry.
]

#proof[
  Take $tau_p=tau_p (o)$ from #xr("sec-eval-height"). At zero evaluation is projection onto the constant coefficient and its kernel is obtained by adjoining a zero to $A_(e-1)$. Thus the discrepancy of evaluation is nonpositive and the height of the kernel is exactly $h(A_(e-1))$. Telescoping gives
  $ D(Y_o)+sum_p tau_p log p<=h(A_(2m)). $
  Apply #xr("section-height"). For $m=0$ the zero filtration and zero errors give the result directly.

  First take finite integral $Z$ with its actual extreme weights as endpoints. Summing #xr("near-cut") for $e=1,...,2m$, the left side is $beta_(Y_P)(N)+m t av(Z)$ by #xr("flag-degree"). On the right the sum of the jet terms without the factor $t$ is $L_o (H_E,Z)+m av(Z)$ by definition. Subtract the mean term to obtain the assertion.

  For finite real weights use the common rounding $Z_theta$ of #xr("rounded-jet"). The mean of the oscillations of these rounded flags is $osc(Z)$ by rounding the two endpoints. The mean of the jet terms is the prescribed real jet term. On the local side all rounded flags belong to one chain. On this chain the metric is the Euclidean metric in the weights with their fixed masses, and the map $L_p$ is isometric by #xr("rays"). Consequently the convex combinations of weight lists give geodesic combinations of the images. Concavity of $b_(Y_P)$ by #xr("busemann-estimates") gives the required lower bound at the average list $t Z$.

  For a bounded limit take finite rational approximations clipped to its supporting interval. Clipping does not increase distance, and the oscillations of the approximations are bounded by the length of this interval. Pass to the limit using #xr("long-real"), #xr("rays") and the Lipschitz estimate for the Busemann function.
]

#cor([An integer approaching zero at several primes],key:"near-integer")[
  For the same data one has
  $ [Y_P,Z]_u >= & log abs(u) (L_o (H_E,Z)-mu av(Z)) \
     &-osc(Z) (h(A_(2m))-D(Y_o)). $
]

#proof[
  Sum over the primes dividing $u$, use the first inequality in the proof of #xr("nearby") and discard the remaining nonnegative errors.
]

#source[Project 11 defines $tau_p$ in #raw("M88585.w099884"). The local comparison is #raw("M54162.w932121"), followed by #raw("M72865.w661151") on a single cut and #raw("w123694") on the filtration. See #raw("M29215.w336928") for #raw("M69642.w002778"). The interval $[-R',R']$ there gives error $2R' tau_p$. The oscillation form here uses a shorter quotient of jets and also allows real weights.]

#problems[
#exercise([Width one])[
  For $Z=1_M$ give the local estimate directly using only the subspace $B_e (o)$. Explain why the first derivatives of a generating list play no role.
]

#exercise([Using more precision])[
  Replace $n I_p (ev_o,A_e)$ by $iota_(n t)(M_u)$ in #xr("near-cut") for integral tests. In an ordinary lattice of finite rank write the resulting error as a sum over elementary divisors. When is the bound by $n I_p (ev_o,A_e)$ sharp?
]
]
