#import "style.typ": *
#let gen=math.op("gen")

= The solution for square-integrable data <ch-optimum>

#intro[The local conditions can now be arbitrary square-integrable filtrations. We will associate to them a single moving filtration. For integral data it is the slope filtration of the vector bundle. For general data it is characterized by a supporting inequality against every moving test. In positive characteristic the ordinary and perfect versions have the same integral solutions but can give different fractional ones.]

== Existence, uniqueness and the error <sec-moving-solution>

Fix distinct $K$-points $P_v$ and local filtrations $Z=(Z_v)_v$ in $Filt(W)$. Use either set of levels of #xr("level-convention"). On the complete metric cone of #xr("sec-cost-approx") put
$ Phi_Z (F)=Delta_Z (F)-1/2 norm(F)^2. $

#thm([The solution of the marked problem],key:"real-solution")[
  There is a unique maximizer $H(Z)$ of $Phi_Z$. Writing $H=H(Z)$, it is characterized by
  $ Delta_Z (H)=norm(H)^2, quad
    Delta_Z (F)<=⟨F,H⟩_gen quad "for every" F. $
  The maximum is $norm(H)^2 slash 2$ and
  $ Phi_Z (H)-Phi_Z (F)>=1/2 d_gen (H,F)^2. $
]

#proof[
  Put $a=sum_v norm(Z_v)$. By #xr("sec-complete-functional") we have $Phi_Z (F)<=a norm(F)-norm(F)^2 slash 2$, and $Phi_Z (0)=0$. Thus the supremum $M$ is finite. For the midpoint $U$ of two tests $F,G$ of finite cost, concavity of $Delta_Z$ and the squared norm identity yield
  $ M>=Phi_Z (U)>=frac(Phi_Z (F)+Phi_Z (G),2)+frac(d_gen (F,G)^2,8). $
  Consequently every maximizing sequence is Cauchy. Completeness and upper semicontinuity give a maximizer, unique by the same inequality.

  Compare $H$ with $s H$ for $s>0$. Differentiating the quadratic $s Delta_Z (H)-s^2 norm(H)^2 slash 2$ at one proves the equality. Now take the point $H_t$ at time $t$ on the geodesic from $H$ to $F$. Concavity and the exact norm formula give
  $ Phi_Z (H_t)>= (1-t)Phi_Z (H)+t Phi_Z (F)
          +1/2 t(1-t)d_gen (H,F)^2. $
  Bound the left side by $Phi_Z (H)$, divide by $t>0$ and let $t$ decrease to zero. This proves the error estimate. Expanding the squares gives the supporting inequality. Conversely these two supporting conditions give back the error estimate, and so characterize the maximizer.
]

The sign of the quadratic term gives a useful criterion for convergence. To identify an approximating sequence with the required solution it suffices to compute its limiting functional value and an upper bound for the supremum agreeing with that value. Neither compactness nor the extraction of a subsequence of the test objects is necessary.

#cor([Mean, motion and stability],key:"real-stability")[
  The solution has
  $ av(H)=sum_v av(Z_v), quad
    0<=overline(b)(H)<=norm(H)(a-norm(H))<=a^2 slash 4, $
  where $a=sum_v norm(Z_v)$. On the same marked set,
  $ d_gen (H(Z),H(Z'))<=sum_v d(Z_v,Z'_v). $
  Every evaluation obeys this distance bound. For a fixed $X in Filt(W)$, at every point $P$,
  $ sum_v ⟨X,Z_v⟩<=⟨X,H(Z)_P⟩. $
]

#proof[
  A constant family of filtrations with value $X$ costs zero, since each cut has a constant representative. Its local value at each mark is $⟨X,Z_v⟩$ by #xr("sec-jet-reward"), rounding and continuity. At level $q$ the normalization leaves this unchanged. Its generic pairing with $H$ is at most the pairing on every fiber by #xr("generic-distance") and approximation. Apply #xr("real-solution") to this family. The choices $X=1,-1$ prove the equality of means. The bound on motion follows from $Delta_Z (H)=norm(H)^2$ exactly as in #xr("motion-bound").

  Add the supporting inequalities for each system with the other solution as test, subtracting the two cross values from the two equalities at the respective solutions. The costs cancel, giving
  $ d_gen (H,H')^2 <=sum_v (L^0_(P_v)(H,Z_v)-L^0_(P_v)(H',Z_v)
       -L^0_(P_v)(H,Z'_v)+L^0_(P_v)(H',Z'_v)). $
  Apply the normalized mixed inequality of #xr("long-real") and divide if the distance is positive. Evaluation contracts this distance.
]

== Agreement with algebraic slopes <sec-exact-solution>

#thm([Recovery of the bundle],key:"recover-bundle")[
  For finite integral inputs the solution is the family of saturated slope subbundles of #xr("ch-saturation") in both choices of levels. In the perfect construction for inputs in $q^(-1) ZZ$, with finitely many weights, it is the normalized family of #xr("divided-slopes") at every point.
]

#proof[
  First take integral inputs. At any allowed level $q$, use the integral bundle for the lifted marks and $q Z_v$. The local terms and cost for a representative at this level are the ordinary ones for the lifted problem divided by $q$. By #xr("system-support") their difference is bounded by pairing with the lifted slope filtration divided by $q$. This last family is exactly the original $H_E$ by #xr("frobenius-modification"). Approximate any test of finite relaxed cost by #xr("cost-recovery"). Both the local terms and the costs converge, so
  $ Delta_Z (F)<=⟨F,H_E⟩_gen. $
  Equality for $H_E$ follows from #xr("bundle-maximum") and #xr("cost-preserved"). The characterization proves the first assertion.

  For weights in $q^(-1) ZZ$ start at level $q$ with integral data $q Z_v$ and use only levels above it. These are cofinal. Normalizing its supporting inequality by $q$ gives the same conclusion, with the new slope weights divided by $q$. Equality for the divided family follows also by homogeneity in the test.
]

#cor([Approximation on the perfect line],key:"perfect-density")[
  In the perfect construction the family $H(Z)$ for any square-integrable inputs is the uniform limit in the fiber metrics of normalized families from ordinary bundles at finite levels.
]

#proof[
  Truncate each input and round to meshes $p^(-a)$ with $a$ tending to infinity. The local filtrations converge in the cone by #xr("fil-complete"). Apply #xr("real-stability") and #xr("recover-bundle").
]

Thus in positive characteristic the construction with all levels is determined by ordinary bundles, Frobenius and continuity. In characteristic zero the variational principle gives a meaning to real weights using the ordinary levels alone. The two procedures need not agree if both are available.

== Two inputs <sec-two-marks>

#prop([Addition on the projective line],key:"two-marks")[
  For two marks and arbitrary inputs $X,Y$, every fiber of the solution is $X joinP Y$ in either construction.
]

#proof[
  In the integral case use coordinates placing the two marks at zero and infinity. In degree $e-1$ the coefficient of $X_0^j X_1^(e-1-j)$ must belong to the intersection of the cuts at $R_1-j$ and $R_2-(e-1-j)$ respectively. Evaluation away from both marks gives the sum of all these intersections. Their thresholds add to $m+1-e$. Any decomposition with $j<0$ or $j>=e$ gives zero, since one threshold exceeds its upper bound. Hence this is exactly the corresponding cut of $X joinP Y$. The family is constant on ordinary points, so its generic distance to that constant filtration is zero. The perfect case for real weights follows by #xr("perfect-density") and continuity of addition.

  For the ordinary construction and finite real inputs round each list of weights by #xr("rounded-jet"), with independent rounding parameters $theta,phi$. The degree of any finite test $F$ by systems is the average of its degrees for the rounded problems. It is therefore bounded by
  $ integral_0^1 integral_0^1 ⟨F,X_theta joinP Y_phi⟩_gen dif theta dif phi, $
  where the second argument is a constant family. On the grid of $X,Y$ the scores of these sums are $floor(x_i+theta)+floor(y_j+phi)$ with means $x_i+y_j$. Pairing with a fixed filtration is concave in these ordered scores by #xr("supermodular"), or its proof applied to the successive cuts of $F$. Thus the upper bound is at most $⟨F,X joinP Y⟩_gen$. Approximation with costs gives the same bound on the full cone.

  For the constant test $X joinP Y$ the bound is attained. Indeed the two pairings with $X$ and $Y$ sum to $norm(X joinP Y)^2$ by the common grid law. Apply #xr("real-solution") and finally #xr("real-stability") to pass from finite to general inputs.
]

The operation with more marks is intrinsically a simultaneous problem. Even with three points, iterating the two-point procedure in an arbitrary order would lose geometric information.

#source[Compare the functional #raw("M82523.w628217.w943908") in project 11 and the two inequalities #raw("M52771.w655702") and #raw("w491445"). In the characterization above the norm equality and supporting bound give both uniqueness and a quantitative estimate of the error at every point.]

#problems[
#exercise([Translation at a mark])[
  Show that increasing the weights of a single input by a real constant $c$ adds $c$ to all the output weights. Use the effect of simultaneous translation on $T_n (Z)$ to compute the change of the local functional, including for a noninteger translation.
]

#exercise([One mark and no marks])[
  Determine the solution when no conditions are imposed and when just one input is given. Relate your calculation to #xr("two-marks").
]
]
