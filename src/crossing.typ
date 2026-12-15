#import "style.typ": *
#let gen=math.op("gen")

= Transversality for real slopes <ch-crossing>

#intro[For integral orders we could apply a differential operator directly to a space of global sections. What replaces that argument for a solution defined by a maximum? We measure the rank which the operator moves across two nested subspaces. Each unit of rank crossing a gap in the slopes has a degree cost. A divided derivative can pay only for a bounded gap.]

== Jets in the completion <sec-limit-jets>

Work on the ordinary line, in any characteristic. Keep $k>=2$, $d=k-2$ and let $P$ be an unmarked point. Take arbitrary square-integrable local inputs $Z$ and write $H=H(Z)$, $Y=H_P$. For every $U in cal(M)$ the subspace $J_(P,n)(U)$ is well defined by continuation from saturated systems. Indeed #xr("degree-loss") gives
$ rho(J_(P,n)(B),J_(P,n)(B'))<=n rho_gen ([B],[B']). $
The map preserves order and multiplies rank by $n$. The identities for truncating jets and dividing jets with zero leading coefficients persist by continuity of the finite linear operations.

#thm([Transversality on the ordinary line],key:"real-crossing")[
  At every unmarked point $P$,
  $ J_(P,n)(H(s)) subset.eq ⨁_(j=0)^(n-1) Y(s-j d) $
  for all $s in RR$ and $n>=1$.
]

We will prove this using only the supporting inequality, the integral order calculation of #xr("hasse-orders") and finite linear operations. The method allows a continuum of slope values and makes no assumption about a splitting of the completed solution.

== The rank crossing a cut <sec-crossing-rank>

Choose a coordinate with a mark at infinity as in #xr("sec-hasse-slope"). This is harmless for systems. An invertible linear change of the homogeneous variables takes linear forms to linear forms, preserves ranks and $b$ at every index, and transports the jet conditions by triangular changes of frame.

Take nested saturated systems $A<=T$ of finite cost. Set $K_0=A$. For $j>=1$ define
$ (K_j)_e=braces(s in (K_(j-1))_e:D_j s in T_(e+j d)). $
Let $U_j$ be the saturation of the system in index $e+j d$ given by
$ T_(e+j d)+D_j (K_(j-1))_e, $
using just $T$ in smaller indices. For $j=1$ these constructions give the kernel and the enlargement of $T$ by the image of a first derivative modulo $T$. For higher $j$ the preceding kernels take account of all lower derivatives.

#lem([The crossing rank],key:"crossing-rank")[
  The systems $K_j,U_j$ are saturated and of finite cost. The number
  $ tau_j=r_(K_(j-1))-r_(K_j)=r_(U_j)-r_T $
  is nonnegative. For the function $delta$ of #xr("sec-before-completion"),
  $ delta(K_(j-1))+delta(T)<=delta(K_j)+delta(U_j)+j d tau_j. $
]

#proof[
  Write $B=K_(j-1)$, $N=K_j$ and $U=U_j$. Assume the assertion about saturation and finiteness already holds for $B$. For any linear form $l$ the product rule in the affine chart is
  $ D_j (l s)=l D_j s+f l' D_(j-1) s. $
  If $s in B_e$, the second term belongs to $T_(e+1+j d)$. This uses $A<=T$ at $j=1$ and the preceding kernel condition otherwise. The factor $f l'$ is read as a form of degree $d+1$. Thus $N$ is stable under multiplication, and division by a nonzero $l$ follows by the saturation of $B$ and $T$. The displayed sums defining $U$ are stable before taking their saturation.

  At each index we have
  $ r(N_e)+r(U_(e+j d))>=r(B_e)+r(T_(e+j d)), $
  by the kernel and image of $D_j$ modulo $T$. Divide by $e$ and pass to the limit. For the reverse rank inequality take any rational point $Q$, choosing its representative for homogeneous evaluation. The operation
  $ s |-> (D_j s)(Q) mod T(Q), quad s in B_e, $
  factors through $s(Q)$. In fact if $s(Q)=0$, write $s=ell_Q s'$ with $s' in B_(e-1)$ and use the product rule. This argument works also at infinity by evaluating the homogenized identity. The induced image in the quotient has rank at most
  $ r(ev_Q B_e)-r(ev_Q N_e). $
  The images in the quotient increase with $e$, by multiplying with a form of value one at $Q$. Their ranks are consequently bounded by $r_B-r_N$ at every index.

  Thus the unsaturated sum in each index has image at every point of rank at most $r_T+r_B-r_N$. Evaluation at sufficiently many points avoiding a denominator, as in #xr("degree-loss"), gives $r_U<=r_T+r_B-r_N$. This proves the equality defining $tau_j$. Returning to the inequality at index $e$ and cancelling the linear terms gives
  $ b(N)+b(U)<=b(B)+b(T)+j d tau_j. $
  In particular both costs are finite.

  For integral local inputs, intersect the four spaces at their respective indices with the section spaces of the modification $E$. By #xr("hasse-orders") the same rank inequality holds,
  $ &r(N_e sect A_e (E))+r(U_(e+j d) sect A_(e+j d)(E)) \
    &quad >= r(B_e sect A_e (E))+r(T_(e+j d) sect A_(e+j d)(E)). $
  Here $A_i (E)$ denotes the numerator space of the bundle, distinct from the test system $A$. Indeed the kernel on the right is precisely the first intersection on the left, and the image modulo the second summand on the right lies in the corresponding quotient on the left. Use the asymptotic formula from the proof of #xr("system-support") and cancel the linear terms. The extra index $j d$ contributes $j d(r_U-r_T)$. This proves the required inequality for integral inputs. Apply the rounding formula of #xr("rounded-jet") and then continuity in the local inputs for the general assertion.
]

== A gap cannot be crossed <sec-gap-crossing>

For any moving subspace $U$, define a finite measure $mu_U$ by the mass of the $H$-weights on $U$. Thus
$ mu_U ([s,infinity))=r(U sect H(s)), quad
  I(U)=integral x dif mu_U (x)=⟨1_U,H⟩_gen. $
If $U<=V$ then $mu_U<=mu_V$ as measures. To see this, on any interval $[s,t)$ the mass is the rank of an intersection modulo its intersection with $H(t)$, which embeds in the corresponding quotient for $V$. The same follows from the two-chain grid of $U<=V$ against the cuts of $H$.

Call a threshold $alpha$ regular for the present proof if
$ overline(b)(H(alpha))<infinity, quad
   Delta_Z (1_(H(alpha)))=I(H(alpha)). $

#lem([Almost all cuts support the maximum],key:"regular-support")[
  Almost every threshold is regular. For regular $alpha>beta$ there exist nested systems $A<=T$ along a sequence with $[A] arrow.r H(alpha)$, $[T] arrow.r H(beta)$ and
  $ e(A)=I([A])-delta(A) arrow.r 0, quad
    e(T)=I([T])-delta(T) arrow.r 0. $
]

#proof[
  Each local term on a filtration is the integral of its values on cuts with the constant subtraction at negative thresholds. Here is a justification at the completion. On bounded intervals of thresholds the assertion follows by approximation, #xr("single-cut") and the bound $abs(l_P (U,Z))<=norm(Z)$ for any subspace. Equivalently, clip a test to $[-R,R]$ first, approximate by finite chains in this interval and use dominated convergence. The integrated cost on the interval is the defining integral. For the pairing $I$ use the same argument with the pair law. Thus the integral on $[-R,R]$ of the nonnegative gap
  $ I(H(s))-Delta_Z (1_(H(s))) $
  equals the pairing of the clipped filtration with $H$ minus its degree. The constant subtractions agree since $av(H)=sum_v av(Z_v)$. As $R$ increases these integrals tend to zero by continuity of the local terms, convergence of the costs and #xr("real-solution"). Therefore the gap vanishes almost everywhere. The cost is finite almost everywhere since its integral is finite.

  Approximate the indicated cuts by two systems with costs tending to their relaxed values. Replace the systems by their meet and join. They are now nested, their families still approach the prescribed cuts, and the sum of their costs did not increase. Lower semicontinuity forces each cost to tend to its respective limit. The assertions on $e$ follow by continuity of the pairings and local terms.
]

#proof(what:[Proof of transversality on the ordinary line])[
  Fix a positive integer $j$ and regular thresholds $alpha,beta$ with $alpha-beta>j d$. Take the sequence from #xr("regular-support"). For each pair construct the systems $K_i,U_i$ for $1<=i<=j$. Put
  $ eta= integral (alpha-x)_+ dif mu_([A])(x)
    +integral (x-beta)_+ dif (mu_W-mu_([T]))(x), $
  with $W$ here denoting the full moving family. Then $eta$ tends to zero. Indeed the mass of the first measure below $alpha$ is at most $rho_gen ([A],H(alpha))$. The mass of the second above $beta$ is at most $rho_gen ([T],H(beta))$. Apply Cauchy–Schwarz using the fixed second moment of $H$.

  By nesting, the measure lost from $K_(i-1)$ to $K_i$ is bounded by $mu_([A])$. The measure gained from $T$ to $U_i$ is bounded by $mu_W-mu_([T])$. Each has mass $tau_i$. Consequently
  $ I([K_(i-1)])-I([K_i])-I([U_i])+I([T])
       >= (alpha-beta) tau_i-eta. $
  Use #xr("crossing-rank") to obtain
  $ e(K_i)+e(U_i)+(alpha-beta-i d) tau_i
      <=e(K_(i-1))+e(T)+eta. $
  Every $e$ is nonnegative by #xr("real-solution") and the inequality of relaxed cost with representative cost. Induction gives $tau_i arrow.r 0$ for every $i<=j$. Thus $[K_j]$ tends to $H(alpha)$.

  In the parameter $t-t(P)$ every section of $K_j$ has its $j$-th coefficient in $T(P)$, by definition and $f(P)!=0$. Passing to the supremum of jets and then to the limit of the systems shows that the $j$-th coefficient of $J_(P,n)(H(alpha))$ lies in $Y(beta)$ whenever $j<n$. Approach $s$ and $s-j d$ from below by regular $alpha,beta$ satisfying the strict gap. Left continuity gives the assertion. The coefficient of order zero is the fiber itself, and the result in any other parameter follows by triangularity.
]

#source[The integral calculation used here is the one in #raw("M90125.w854636") of project 11. The argument with the ranks $tau_j$ uses the completed variational problem and proves the higher-order constraint for arbitrary real input on the ordinary line.]

#problems[
#exercise([A strict gap])[
  In the three-line example of #xr("moving-KS") explain why the coefficient restriction across a gap strictly greater than one is compatible with a nonzero first derivative across a gap of exactly one.
]

#exercise([Finitely many slopes])[
  Assume every solution cut is a test subbundle and there are only finitely many slopes. Derive the crossing bound using exact nested subbundles in place of the two approximating sequences.
]
]
