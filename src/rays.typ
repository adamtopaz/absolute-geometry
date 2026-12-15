#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= From filtrations to geodesic rays <ch-rays>

#intro[How far apart are two rational directions when viewed at a prime? Two lines may have the same reduction for many successive precisions. Geodesics associated to them then start out together. We will recover the distance of the original directions from their separation far along the rays. The first correction to that distance will measure arithmetic contact.]

== A map from the cone <sec-ray-map>

Fix a place and an arity $m$. We work with square-integrable filtrations of a generic space of rank $m$ using #xr("ch-filtration") with all masses multiplied by $m$. Thus $av(X)$ will mean the integral of the weight, and its average per coordinate is $av(X) slash m$. We may take the rational lattice of #xr("comparison-cuts") or the whole generic lattice of #xr("pure-field"). Write $P(U)$ for the pure integral representative of a subspace $U$. Its generic rank is $r(U)$.

For finite filtrations it is convenient to use *increasing* weights
$ x_0<x_1<dots<x_k, quad
   U_i=X(x_i), quad P_i=P(U_i), $
so $P_0=O$ and $P_(k+1)=0$ by convention. Define
$ L(X)=sum_(i=0)^k P_i [x_i]. $
Here the sum is an integral sum of profiles. Inserting repeated cuts at intermediate heights has no effect. Write $X+c$ for addition of $c$ to every weight.

#thm([Realization of a direction],key:"rays")[
  There is a unique continuous extension of $L$ to the complete cone with values in $cal(X)_m$. It satisfies
  $ L(X+c)&=L(X)[c], quad ell(L(X))=av(X), \
    d_L (L(X),L(Y))&<= d(X,Y). $
  The last inequality is equality when the cuts of $X$ and $Y$ lie on a common chain. In particular $u |-> L(u X)$ for $u>=0$ is a geodesic ray of speed $norm(X)$ starting at $O$, constant for $X=0$. For the observation flags of an arithmetic rank one has $L(F_x)=A_x$.
]

#proof[
  For a finite filtration the translation formula is immediate, and #xr("finite-index") gives
  $ ell(L(X))=m x_0+sum_(i=1)^k (x_i-x_(i-1))r(U_i)=av(X). $
  In particular the lattice is bounded. For a second finite filtration $Y$ and $t in RR$ let $Z$ have cuts $X(a)+Y(a-t)$ in the generic lattice. The inclusions of the individual pure representatives give
  $ L(X)+L(Y)[t]<=L(Z). $
  By modularity and integration of the ranks of cuts,
  $ D_t (L(X),L(Y))<=av(Z)-av(Y)-m t=D(X,Y;t). $
  This last difference is the integral of $r(X(a)+Y(a-t))-r(Y(a-t))$ over $a$. Apply #xr("threshold-rel") and #xr("local-distance"). When all the cuts are comparable the larger one in each sum supplies its own pure representative. We then have equality throughout.

  Extend by #xr("fil-complete") and #xr("local-CAT"). When approximating two filtrations on one chain by rounding and clipping, all the cuts remain on the chain. This proves the ray assertion, including the speed by comparison with the scalar filtration of weight zero.

  For $F_x$, clip at $-M,M$ and round down to a mesh of size $1 slash M$ for positive integers $M$. The resulting lattice is contained in $A_x+O_(-M)$ by #xr("spectrum-ray") and #xr("comparison-cuts"). Its limit is therefore contained in $A_x$ by #xr("lattice-tails"). The degrees agree by the single-flag distribution and the degree formula just proved. Strictness gives equality.
]

This construction commutes with every symmetry carrying pure representatives to pure representatives and preserving the translation action. It also respects direct sums, by the finite formula and continuity.

== What survives at large distances <sec-asymptotic-rays>

#thm([Distance at infinity],key:"ray-limit")[
  For every pair of square-integrable filtrations,
  $ lim_(u arrow.r infinity) frac(d_L (L(u X),L(u Y)),u)=d(X,Y). $
  The quotients are nondecreasing for $u>0$.
]

#proof[
  Convexity of distance between the rays gives monotonicity. For finite filtrations fix $t$ and form the decreasing list of integral profiles
  $ R(a)=P(X(a))+P(Y(a-t)) $
  at the ordered union of the two sets of weights, the second shifted by $t$. The lattice formed with these profiles at heights $u a$ is exactly $L(u X)+L(u Y)[u t]$. Its saturated counterpart is $L(u Z)$ in the notation of the preceding proof. By #xr("finite-index") the difference of degrees is $o(u)$. To see this even when the total index is infinite, the lower terms $B_i$ in that lemma contain $O_(-u(a_i-a_0))$ at step $i$. Hence the increment there is at most $iota_(u(a_i-a_0)) (R(a_i))$, which is $o(u)$ by #xr("purity-criterion").

  Subtract $ell(L(u Y)[u t])$ from both degrees and divide by $u$. This proves convergence of the directed differences to $D(X,Y;t)$. For $t>=0$ these quotients are dominated by that same function by #xr("rays"). Use both orientations and integrate. The change of variables from $u t$ to $t$ contributes the second factor $u$ in the squared distance formula. This proves the limit for finite filtrations.

  Finally $X |-> L(u X)$ has Lipschitz constant at most $u$, so errors after division by $u$ are uniform in the scale. Approximation proves the result for the whole cone.
]

#ex([Two lines])[
  At a prime let $U,V$ be the lines in two coordinates generated by $(1,0)$ and $(1,p^e)$, with $e$ a nonnegative integer. Write $1_U$ for the filtration with weight one on $U$ and zero on the rest. With $X=1_U$, $Y=1_V$ one has $d(X,Y)^2=2$. For $0<=t<=u$,
  $ D_t (L(u X),L(u Y))=(u-t-e)_+. $
  Indeed, after adding the second line at height $u+t$, the first contributes the difference of the two generators at height $u$, over the floor of height $t$. The remaining coordinate is multiplied by $p^e$. The same computation works in reverse. Thus
  $ d_L (L(u X),L(u Y))^2=2(u-e)_+^2. $
  The rays agree up to time $e$. The coefficient of $u$ in the eventual quadratic polynomial is $-4e$.
]

== Heights in a direction <sec-busemann>

#defn([Busemann function],key:"busemann")[
  For $A in cal(X)_m$ put
  $ beta_X (A)=lim_(u arrow.r infinity)
     frac(u^2 norm(X)^2-d_L (A,L(u X))^2,2u). $
  We choose the sign for which $beta_X (L(X))=norm(X)^2$. Write $X^circ=X-av(X) slash m$ for the centered filtration and $b_X=beta_(X^circ)$.
]

#prop([The two Lipschitz estimates],key:"busemann-estimates")[
  The limit exists. The function is concave along geodesics and satisfies
  $ abs(beta_X (A)-beta_X (B))<=norm(X)d_L (A,B), $
  $ abs((beta_X-beta_Y)(A)-(beta_X-beta_Y)(B))
       <=d(X,Y)d_L (A,B). $
  It is positively homogeneous in $X$ and $beta_(X+c) (A)=beta_X (A)+c ell(A)$. Moreover,
  $ ⟨X,Y⟩<=beta_X (L(Y)), $
  $ d_L (A,L(X))^2<=d_L (A,O)^2+norm(X)^2-2 beta_X (A). $
]

#proof[
  For $norm(X)>0$, factor the numerator as a difference of squares. By the triangle inequality $u norm(X)-d_L (A,L(u X))$ increases with $u$ and is bounded in absolute value by $d_L (A,O)$. The remaining factor tends to $norm(X)$. This gives existence, concavity by convexity of distance and the first estimate. For $X=0$ the function vanishes. Homogeneity follows by changing parameter and the scalar formula by the translation identity in #xr("sec-relative-weights").

  In a CAT(0) space with metric $d'$ one has
  $ abs(d'(A,C)^2+d'(B,D)^2-d'(A,D)^2-d'(B,C)^2)
     <=2d'(A,B)d'(C,D). $
  Indeed #xr("cube") for a square first bounds the left side by $d'(A,B)^2+d'(C,D)^2$ using both orders. Subdivide $A B$ into $n$ and $C D$ into $l$ equal parts along their geodesics. Add over all pairs of subintervals. The left sides before absolute values telescope, and the bound becomes
  $ frac(l,n)d'(A,B)^2+frac(n,l)d'(C,D)^2. $
  Taking the infimum proves the claim. Apply it to $C=L(u X)$, $D=L(u Y)$ and divide by $2u$. Use #xr("rays") and pass to the limit.

  For the pairing bound use $d_L (L(Y),L(u X))<=d(Y,u X)$ and expand the square by the pair law. For $u>1$ apply the curvature inequality at parameter $1 slash u$ on the segment from $O$ to $L(u X)$, measuring from $A$. Rearranging gives the bound with $(1-1 slash u)d_L (A,O)^2$ in place of the first term and the defining quotient in place of $beta_X (A)$. Send $u$ to infinity.
]

#source[For the map from filtrations and the centered convention compare project 11, #raw("M18843.w877358"), #raw("v885041"), #raw("b"), #raw("w453492") and #raw("w429547"). The sign and the squared-distance definition are in #raw("M08252.w427330"). The archive uses a downward translation parameter where we write an upward one.]

== The degree of a subspace <sec-sub-deg>

For a pure representative $P$ and $O_(-M)<=A<=O_M$ define
$ ell_P (A)=rel(A sect P[M],P[-M])-M r(P). $
This is the degree induced on the subspace in its own rank. The interval may be enlarged, since purity fixes the upper intersection and the change at the lower end is exactly the change of the subtracted term. Common intersection contracts directed difference. Consequently
$ abs(ell_P (A)-ell_P (B))<=rho(A,B). $
In particular $ell_P$ extends to arbitrary $A in cal(X)_m$ by clipping.

#thm([A flag measures successive degrees],key:"flag-degree")[
  For finite $X$ with the weights and cuts of #xr("sec-ray-map"),
  $ beta_X (A)=x_0 ell(A)+sum_(i=1)^k (x_i-x_(i-1))ell_(P_i) (A). $
]

#proof[
  By continuity take $A$ bounded by $M>0$. Subtract $x_0$ from all weights using the scalar formula, so $x_0=0$. Put $T=L(u X)$. The defining quotient of $beta_X (A)$ is
  $ frac(1,u) integral_0^infinity
      (D_s (T,O)-D_s (T,A)-D_s (A,T)) dif s, $
  since $T>=O$. The last term vanishes for $s>=M$ and is uniformly bounded by $m M$. The difference of the first two terms is bounded by $rho(A,O)$ by contraction in the second argument. It vanishes above $u x_k+M$.

  On the interval $u x_(i-1)+M<=s<=u x_i-M$ all summands of $T[-s]$ of index less than $i$ are contained in $O_(-M)$. The sum of the others contains $P_i [M]$ and is contained in $P_i [u x_k-s]$. Thus $T[-s] sect O_M$ is the sum of the low terms and $P_i [M]$, by modularity and purity. Intersecting further with $A$ or $O$ retains those low terms. They contain $O_(-s)$ and are contained in $O_(-M)$. By modularity their contribution cancels on subtracting the two lengths, since their intersection with $P_i [M]$ lies in $P_i [-M]$. More explicitly, writing $B$ for the low terms and $P=P_i$, for $C=A,O$ one has
  $ rel(T[-s] sect C,B)=rel(P[M] sect C,P[M] sect B). $
  The difference for $A$ and $O$ is precisely $ell_P (A)$. Hence $D_s (T,O)-D_s (T,A)=ell_(P_i) (A)$ throughout this interval.

  The omitted intervals have total length bounded independently of $u$. Integrate, divide by $u$ and take the limit.
]

The single-step case reads $beta_(1_U)=ell_(P(U))$. In particular this degree is concave on local geodesics. The theorem also gives a direct interpretation of centering. It subtracts from each induced degree the proportion of total degree predicted by rank.

#problems[
#exercise([One pure direction])[
  With $P=P(U)$ prove $ell_P (A)=ell(A)+M r(P)-ell(A+P[M])$ whenever $A$ is bounded by $M$. Extend the identity to any finite degree $A$ with $A<=O_M$ by allowing the lower bound in the degree calculation to tend to minus infinity.
]

#exercise([Slopes of an apartment])[
  Show that two finite filtrations sharing a chain generate a flat sector in $cal(X)_m$. Describe the Euclidean metric explicitly in terms of the successive rank increments.
]

#exercise([Asymptotic rigidity])[
  Suppose two geodesic rays of the form $u |-> L(u X)$ and $u |-> L(u Y)$ have bounded distance. Prove $X=Y$. If one changes their origins by scalar translations, describe exactly when the new rays have bounded distance.
]
]
