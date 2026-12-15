#import "style.typ": *

= The metric space at a place <ch-building>

#intro[Two classical lattices over a discrete valuation ring have a list of relative elementary divisors. In our geometry the list is a measure on the real line. The sum of absolute values gives the length metric, while the sum of squares gives a second metric with nonpositive curvature. An argument on a cube of independent experiments will use that curvature to recover exact equality from a bounded error.]

== Relative weights <sec-relative-weights>

Work in one finite degree lattice of arity $m>=1$ as in #xr("finite-degree-lattice"). Write
$ D_t (A,B)=delta(A,B[t])=ell(A+B[t])-ell(B)-m t. $
One has $D_t (A,B)-D_(-t) (B,A)=ell(A)-ell(B)-m t$.

#prop([Relative distribution],key:"relative-distribution")[
  There is a unique positive measure $sigma_(A B)$ of mass $m$ and finite first moment on $RR$ for which
  $ D_t (A,B)=integral_RR (z-t)_+ dif sigma_(A B) (z). $
  Reversing the order reflects the measure. Its first moment is $ell(A)-ell(B)$ and its first absolute moment is $rho(A,B)$. Translating $A$ by $c$ translates the measure by $c$.
]

#proof[
  The function $D_t$ is decreasing and $m$-Lipschitz. It is convex, since for $h>0$ the increment of $ell(A+B[t])$ from $t$ to $t+h$ is
  $ delta(B[h],A[-t]+B), $
  which increases with $t$. Moreover $D_t arrow.r 0$ as $t arrow.r infinity$. Indeed clip both lattices to $[O_(-M),O_M]$, where the assertion holds with vanishing for $t>=2M$, and use uniform approximation by #xr("lattice-tails").

  The reflection identity gives slope $-m$ at the negative end and slope zero at the positive end. The negative of the right derivative of $D_t$ is a decreasing right-continuous function with these corresponding tail values $m,0$. Use it for the open upper tail $sigma_(A B) ((t,infinity))$. Integrating it to infinity proves the formula and also uniqueness. Reflection follows by taking second derivatives in the distributional sense, or comparing the jumps and increments of the one-sided derivatives. At zero the two orientations give the integrals of the two parts of $z$. The final statements follow.
]

#defn([Quadratic distance],key:"local-distance")[
  Define
  $ d_L (A,B)^2 &=integral_RR z^2 dif sigma_(A B) (z) \
    &=2 integral_0^infinity (D_t (A,B)+D_t (B,A)) dif t. $
  Denote by $cal(X)_m$ the set of $A$ for which $d_L (A,O)$ is finite.
]

The equality follows by Tonelli. We have $rho(A,B)<=sqrt(m) d_L (A,B)$. Translating one argument gives
$ d_L (A[c],B)^2=d_L (A,B)^2+2c(ell(A)-ell(B))+m c^2. $
For $A=⨁_i O_(a_i)$ and $B=⨁_i O_(b_i)$ the measure is the sum of the point masses at $a_i-b_i$. The translation identity splits off the mean weight as a Euclidean factor.

== A comparison with long intervals <sec-window>

Call $A$ bounded by $M$ when $O_(-M)<=A<=O_M$. For $R>M$ give $[O_(-R),O_R]$ the rank $(ell+m R) slash (2R)$ of mass $m$. Apply the filtration metric of #xr("ch-filtration") with this rank, multiplying the squared distances of the probability normalization by $m$. Write $d_R$ for it. The proofs there use only a complete modular lattice with continuous strict rank.

#lem([Long intervals],key:"long-band")[
  The cuts
  $ X_A^R (a)=(A[-a] sect O_R)+O_(-R) $
  form a bounded filtration. For $A,B$ bounded by $M$,
  $ lim_(R arrow.r infinity) d_R (X_A^R,X_B^R)=d_L (A,B). $
]

#proof[
  The cuts are decreasing, continuous for the length metric, full below $-R-M$ and zero above $R+M$. The joint law has $abs(u-v)<=2M$, since $A<=B[2M]$ and conversely. For $0<=t<=2M$ the integrated directed difference of #xr("threshold-rel") is
  $ frac(1,2R) integral_RR delta(X_A^R (a),X_B^R (a-t)) dif a, $
  with the integrand here measured in the original lengths. In $abs(a)<=R-3M$ neither cut needs clipping. Their difference is exactly $D_t (A,B)$ by translation. Outside $abs(a)<=R+3M$ the integrand vanishes. Throughout, it is bounded by $D_t (A,B)<=2m M$ because a common clipping contracts directed differences. The integral with its prefactor therefore tends to $D_t (A,B)$ uniformly for these $t$. Both directed differences vanish for $t>=2M$. Use the two orientations in #xr("threshold-rel").
]

The long interval has turned translation of a lattice into translation of the weights of a filtration, apart from an error at the ends. We need the same comparison for geodesics.

#lem([Interpolation of bounded filtrations],key:"continuous-grid")[
  For two bounded filtrations $X,Y$ and $0<lambda<1$, the cut of the geodesic at parameter $lambda$ and level $a$ is
  $ ⋀_(s<a) ⋁_((1-lambda)u+lambda v>=s) (X(u) sect Y(v)). $
]

#proof[
  For finitely many steps this is the grid of #xr("sec-grid-interp"). In general round both weights down on a mesh of width $h$ containing fixed bounds for the weights. Write $J_s$ for the inner join, and $M_h$ for the interpolated rounded filtration. The rounded cut at $u$ is contained in the original one at $u$, and contains the original one at $u+h$. Hence
  $ J_(a+h)<=M_h (a)<=J_a. $
  The geodesics converge in distance by #xr("sum-Lipschitz"). With $h$ decreasing geometrically, #xr("threshold-rel") gives convergence of their cuts in rank distance for almost every $a$, by summability of the integrated errors. At each continuity point of the decreasing ranks of $J_s$, the two outer cuts converge to the same value. Left continuity now gives the formula everywhere.
]

#thm([The local space],key:"local-CAT")[
  The space $(cal(X)_m,d_L)$ is a complete CAT(0) space. Between bounded endpoints $A,B$ its geodesic at parameter $lambda$ is
  $ C_lambda = ⋁_(u in RR) (A[-lambda u] sect B[(1-lambda)u]). $
  It has degree $(1-lambda)ell(A)+lambda ell(B)$, also for arbitrary endpoints.
]

#proof[
  For bounded endpoints the triangle inequality and separation follow from #xr("long-band") and the first absolute moment bound. Fix a common bound $M$. In the expression for $C_lambda$ we may restrict to $abs(u)<=2M$. For $u>=2M$ the first lattice is contained in the second and decreases. For $u<=-2M$ the same argument holds with their roles reversed. The join is bounded by $M$ because one of the two shifts is nonpositive, and the term at zero contains $O_(-M)$.

  Compare the geodesic from $X_A^R$ to $X_B^R$ with $X_(C_lambda)^R$. In #xr("continuous-grid") one can impose equality in the score constraint by decreasing both input levels. Write them as $s+lambda u$ and $s-(1-lambda)u$. The same containment argument restricts to $abs(u)<=2M$ even after clipping. For $abs(s)<R-3M$ there is then no clipping, so the inner join is $C_lambda [-s]$. Taking left limits gives equality of the two filtrations throughout the interior.

  Each filtration lies between $X_(O_(-M))^R$ and $X_(O_M)^R$ in cut order. This is immediate for $C_lambda$ and follows from monotonicity of #xr("continuous-grid") for the interpolant. The joint law of the two filtrations thus has absolute difference of weights at most $2M$. At any cut their rank distance is at most $2m M slash (2R)$. The cuts agree outside two end intervals of total length at most $8M$. Their integrated rank distance tends to zero. Since $abs(z)^2<=2M abs(z)$ on the range of differences, the squared distance tends to zero as well.

  Apply the geodesic and curvature identities on the bands and take limits using #xr("long-band"). This proves them on bounded lattices. The mean of $X_A^R$ tends to $ell(A)$, where by mean here we use the integral against the measure of mass $m$. Indeed subtract the mean of $X_O^R$, which is zero by symmetry. In the interior the rank difference is $ell(A) slash (2R)$, and on the end intervals it is bounded by $m M slash (2R)$ in absolute value. Linearity of the mean along the band geodesic proves the degree identity.
It remains to prove the completion statement. Common clipping contracts $D_t$ for $t>=0$. In fact $(tau_M B)[t]$ uses higher clipping bounds than $tau_M (B[t])$, so contains it. Consequently the squared distances of the common clippings converge to the original ones, by pointwise convergence and Fatou's lemma together with this upper bound, allowing infinity. The triangle inequality therefore passes to arbitrary endpoints and gives finiteness on $cal(X)_m$.

  A $d_L$-Cauchy sequence converges first in $rho$ by the first moment bound. The integral formula is lower semicontinuous under this convergence, so the limit belongs to $cal(X)_m$ and is the $d_L$-limit. Conversely for $A$ in the space the distances $d_L (A,tau_M A)$ tend to zero. For $t>=0$ the two directed integrands are bounded by $D_t (A,O)$ and $D_t (O,A)$ respectively. For the first bound use $tau_M A>=A sect O$, and for the second use $tau_M A<=A+O$ together with $A<=A[t]$. Both integrands tend to zero. Dominated convergence proves density. Geodesics between bounded approximants converge by convexity of distance, and the curvature and degree identities pass to the limit.
]

#cor([Separation of the mean],key:"split-mean")[
  The map $A ↦ (A[-ell(A) slash m], ell(A) slash sqrt(m))$ identifies $cal(X)_m$ isometrically with the metric product of its degree-zero part and a real line. Every translation and every symmetry preserving the degree and the translation action acts isometrically.
]

#proof[
  The translation identity for squared distance proves the splitting and shows that degree zero is perpendicular to the translation direction. An order automorphism preserving degrees and commuting with translations preserves $D_t$ for all $t$.
]

== The inequality on a cube <sec-cube>

#lem([Diagonals of a cube],key:"cube")[
  Map the vertices of a $q$-dimensional binary cube arbitrarily into a CAT(0) space. The sum of the squared lengths of its long diagonals is at most the sum of the squared lengths of its edges, counting each pair once. In particular, if all edges have length $d_0$, the average squared length of a long diagonal is at most $q d_0^2$.
]

#proof[
  For a quadrilateral take the midpoint of one diagonal. Apply the midpoint inequality of #xr("cat0") to both other vertices. The square of the second diagonal is at most twice the sum of their squared distances to the midpoint by the triangle inequality. Combining the bounds gives the assertion for a square.

  The case $q=1$ is equality. For $q>=2$ separate the two $(q-1)$-dimensional faces according to the last bit. For each opposite pair in the first face use its two corresponding vertices in the second face to form a quadrilateral. Its diagonals are the desired long diagonals. Its sides consist of one long diagonal in each face and two edges across the faces. Sum the square inequalities and use induction in the faces. The counts are $2^(q-1)$ diagonals and $q 2^(q-1)$ edges.
]

At a prime write $A_x$ for the generating lattice of #xr("generating-lattices"). For a pair of flags on any one sample the matrix with columns $1,1$ measures the directed difference
$ D_t (A_x,A_y)=f_p ((1,x,0),(1,y,t))-t. $
In the real geometry the corresponding value is $bb(E)(X-Y-t)_+$ under the pair law. For an arithmetic rank the comparison $f_p<=J$ shows that $A_x in cal(X)_1$ by using the pair with $0$. More generally
$ d_L (A_x,A_y)<=d(F_x,F_y). $
The global inequality of #xr("arith-rank") gives a uniform lower bound for each directed difference, up to the constant $log 2 slash log p$.

#thm([Exactness for all pairs],key:"pair-exact")[
  For every arithmetic rank, every prime and every pair of labels on a common experiment,
  $ f_p ((1,x,a),(1,y,b))=J((1,x,a),(1,y,b)) $
  for all $a,b in RR$. Thus $sigma_(A_x A_y)$ is the law of $X-Y$, and $d_L (A_x,A_y)=d(F_x,F_y)$.
]

#proof[
  Take $q$ independent copies of the pair. For every binary word $omega$ choose $x$ or $y$ in each block according to the bit, and let $z_omega$ be the simultaneous observation of the choices in their independent blocks. Map this cube to $A_(z_omega)$. By the common independent context law every edge has length $d_0=d_L (A_x,A_y)$, since all the other choices agree at its two ends.

  Choose $omega$ uniformly and compare it to its bitwise complement. By #xr("convolution") the difference of the real weights for this ordered diagonal has, after averaging over the words, the distribution of
  $ S_q=sum_(i=1)^q eps_i (X_i-Y_i), $
  where the pairs are independent with the original law and the signs are independent fair signs. In particular $S_q slash sqrt(q)$ has second moment $d^2=d(F_x,F_y)^2$. The local pair bound gives, in each orientation, a loss at most $c_p=log 2 slash log p$ at every $t$.

  Average the squared local diagonal distances and integrate only to $R sqrt(q)$ in #xr("local-distance"). By #xr("cube") and the real difference law,
  $ q d_0^2 >= 2 integral_0^(R sqrt(q)) bb(E)(abs(S_q)-t)_+ dif t
        -4 c_p R sqrt(q). $
  Dividing by $q$ changes the integral term to $bb(E) g_R (S_q slash sqrt(q))$, where
  $ g_R (u)=2 integral_0^R (abs(u)-v)_+ dif v
      = u^2-(abs(u)-R)_+^2. $
  For fixed $R$ the error tends to zero. By the central limit theorem $S_q slash sqrt(q)$ converges in distribution to $d Z$ with $Z$ standard normal. Applying weak convergence first to the bounded continuous functions $min(g_R,N)$ and then taking $N$ to infinity gives $d_0^2>=bb(E)g_R (d Z)$. Now send $R$ to infinity by monotone convergence to get $d_0^2>=d^2$. The reverse inequality was already proved.

  Both directed differences at the prime lie below their real counterparts. Their integrated sums are equal and all four functions are continuous. This forces equality separately for every $t>=0$. Reverse the labels and translate both offsets to cover all pairs of real offsets. Uniqueness in #xr("relative-distribution") gives the asserted law.
]

#source[Compare #raw("M11166.lean") for the cube and its common contexts, #raw("M94333.w487620") for the nonnegative parameter and #raw("M12870.w845403") for both signs in project 11. Averaging over opposite words lets us use the elementary central limit theorem, without assuming that every pair law is already Gaussian.]

#rem([What is exact])[
  The theorem concerns the row $(1,1)$ with arbitrary labels and offsets. A multiplier such as $p$ on a column still shifts its local height. Even without such multipliers a family of more than two columns may have an integral deficiency. The discrepancy is what makes the arithmetic comparison informative.
]

#problems[

#exercise([Contraction with a common floor])[
  Prove that adjoining $O_b$ to both arguments contracts $d_L$. Do the same for intersection with $O_b$. Determine when equality holds for two lattices on the scalar line.
]

#exercise([Independent signs])[
  Give a second proof of #xr("pair-exact") assuming the pair law Gaussian. Explain why equality of the second moments alone would not justify discarding the large-$t$ part of the integral uniformly in $q$.
]

#exercise([One growing error])[
  Show that the cube proof still works if the uniform bound on the loss is replaced on each interval $[0,R sqrt(q)]$ by $o(sqrt(q))$, for every fixed $R$, uniformly over the diagonal pairs.
]
]
