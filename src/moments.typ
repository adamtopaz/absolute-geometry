#import "style.typ": *

= The law seen from a subspace <ch-moments>

#intro[The scalar in the definition of a Euclidean family is an exponential of a squared norm. We can now explain why this is exactly the right function for producing normal laws. We recover the Laplace transform of a cut from a one-dimensional grid of subspaces. Changing the starting point of the ray changes the probability law by an exponential tilt.]

== A formula without a probability model <sec-cut-transform>

Fix a bottom $B$ as in #xr("sec-opposite-rays") and abbreviate $mu(X)=r(X,B)$ and $A(a)=A_B (a)$. Write
$ M_B (xi)=mu(A(xi,0)), quad
  m(a)=mu(A(a))=exp(c) M_B (xi) quad "for" a=(xi,c). $
The first equality in the expression for $m$ is the definition and the second uses height scaling. Every $m(a)$ is positive and finite. For $h in E$ define a real random variable in distribution by its closed upper tail
$ Prob(X_(h,a)>=b)=frac(mu(R_h^B (b;a)),m(a)). $
These are ordinary probabilities obtained by normalizing dimension in the interval $[B,A(a)]$.

#lem([Tail estimates],key:"cut-moments")[
  The indicated law exists and has finite exponential moments of all real orders. The cuts are square-integrable filtrations in the sense of #xr("L2-filtration").
]

#proof[
  We have monotonicity and left continuity from #xr("ray-cut"). For $y>0$ the single term at parameter $y$ bounds the proposed tail by
  $ exp(-y b) M_B (xi+y h) slash M_B (xi). $
  The corresponding bound in direction $-h$ at threshold $-b$ bounds the deficit from one, by #xr("ray-cover"). These give the limits at the two ends and exponential tail bounds with any fixed exponent. Strictness and monotone convergence in the interval give the two limits of the cuts themselves.
]

#thm([Laplace transform of a ray],key:"cut-laplace")[
  The identity
  $ bb(E) exp(t X_(h,a))=frac(M_B (xi+t h),M_B (xi)) $
  holds for every real $t$.
]

#proof[
  First consider $t=1$. For $b_0<dots<b_k$ form the subspaces
  $ L_i=R_h^B (b_i;a+b_i). $
  At each $i>0$ their earlier join is contained in $A(a+b_(i-1))$. By #xr("localize-ray"),
  $ L_i and ⋁_(j<i) L_j = R_h^B (b_i;a+b_(i-1)). $
  Indeed intersection with the indicated upper bound gives the right side, which is already below $L_(i-1)$. Write $p(b)=Prob(X_(h,a)>=b)$. Translation of input heights by $b_i$ multiplies the sizes of these ray cuts by $exp(b_i)$ by #xr("relative-shifts"), including the decreasing limits. Therefore
  $ frac(mu(⋁_i L_i),m(a)) =
    e^(b_0) p(b_0)+sum_(i=1)^k (e^(b_i)-e^(b_(i-1)))p(b_i). $
  This is a lower sum for $integral_RR e^b p(b) dif b$. On compact intervals the lower sums converge to the integral, and the tails are integrable by #xr("cut-moments"). The supremum of the sizes of the finite joins is the size of $A(a+(h,0))$ by #xr("ray-reconstruct"). On the other hand, integration first for a fixed value of $X_(h,a)$ gives
  $ integral_RR e^b p(b) dif b=bb(E) exp(X_(h,a)). $
  This proves the desired equality for $t=1$.

  For $t>0$, replace $h$ by $t h$ and change parameter on the ray to obtain the law of $t X_(h,a)$. For negative $t$ we need reflection. By #xr("ray-cover") the two upper tails for $h,b$ and $-h,-b$ sum to at least one. By #xr("ray-gap") for $h,b+epsilon$ and $-h,-b$ they sum to at most one. At continuity points of the first law, letting $epsilon$ decrease to zero proves that the two variables for $h$ and $-h$ have reflected laws. Such points determine both distributions. The value at $t=0$ is immediate.
]

For the bottom $K(0,0)$, $M_B (xi)=exp(norm(xi)^2 slash 2)$. Expanding the square in the quotient gives
$ bb(E) exp(t X_(h,a))=exp(t ⟨xi,h⟩+t^2 norm(h)^2 slash 2). $
In particular the variance is fixed by the displacement. The starting height cancels completely.

== Exponential tilts <sec-tilted-cuts>

Let $nu$ be a positive finite nonzero Borel measure on $E$, with finite exponential moments in every direction. Suppose that
$ M_B (xi)=integral_E exp(⟨xi,z⟩) dif nu(z). $ <bottom-law>
Define the probability measure $nu_xi$ by
$ dif nu_xi (z)=exp(⟨xi,z⟩) dif nu(z) slash M_B (xi). $
For the basic bottom $K(0,0)$ we have this representation with the standard Gaussian measure $gamma$ on $E$. In orthonormal coordinates it is the product of the standard real normal laws. Completing the square shows that $gamma_xi$ is the translate of $gamma$ by $xi$.

#lem([Uniqueness of the law],key:"mgf-unique")[
  Finite measures with all exponential moments are determined by their Laplace transforms on an open box.
]

#proof[
  In coordinates the transforms extend to entire functions of each complex variable, by dominated convergence. On a bounded box of real parts and with any fixed polynomial factor, domination follows by a finite sum of real exponentials using slightly larger coordinate bounds. Apply the one-variable identity theorem successively on the intervals of the box. The characteristic functions therefore agree. To recall the last uniqueness step, multiply them by $exp(-epsilon norm(t)^2 slash 2)$ and take inverse Fourier integrals. Fubini and the Gaussian integral identify the results with the densities of convolution with a centered Gaussian of covariance $epsilon Id$. These measures tend weakly to the original ones as $epsilon$ decreases to zero.
]

#thm([Two cuts at a general base],key:"tilted-pair")[
  Under #link(<bottom-law>)[the integral hypothesis], the joint law of $R_h^B (dot.op;a)$ and $R_k^B (dot.op;a)$ in the interval of mass $m(a)$, normalized to mass one, is the law of
  $ (⟨h,Z⟩,⟨k,Z⟩), quad Z " of law " nu_xi. $
  Moreover as filtrations in this interval,
  $ R_h^B (dot.op;a) joinP R_k^B (dot.op;a)=R_(h+k)^B (dot.op;a). $
]

#proof[
  #xr("cut-laplace") and #xr("mgf-unique") give the one-direction laws. For this proof denote the three filtrations by $X,Y,U$. By #xr("localize-ray"),
  $ X(u) and Y(v)<=U(u+v). $
  Thus $X joinP Y<=U$. For clarity, the sum at threshold $b$ is the meet, over $s<b$, of joins of $X(u) and Y(v)$ with $u+v>=s$. On finite grids this is the construction of #xr("grid"). Taking increasingly fine grids recovers the indicated cuts by the tail formula for the sum and left continuity, as in #xr("degree-exact").

  The mean of the sum is the sum of the means, by the law of the two filtrations. The one-direction laws show that this is also the mean of $U$, since $⟨h+k,Z⟩=⟨h,Z⟩+⟨k,Z⟩$. The difference of upper tails is nonnegative with integral zero. By left continuity it vanishes everywhere and strictness gives equality of the filtrations.

  Scaling a direction by any positive number scales its filtration by that number. Hence under the pair law the distribution of every positive linear combination coincides with the corresponding distribution for the two linear forms. The joint exponential moments are finite by Cauchy–Schwarz and #xr("cut-moments"). The transforms now agree in the positive quadrant. Use #xr("mgf-unique").
]

#cor([Normal laws at the ordinary bottom],key:"strip-normal")[
  At $B=K(0,0)$ the pair law is Gaussian, with mean and covariance
  $ vec(⟨h,xi⟩,⟨k,xi⟩), quad
    mat(norm(h)^2,⟨h,k⟩;⟨k,h⟩,norm(k)^2). $
  This includes dependent directions and zero vectors. At base $(0,0)$, $F_h joinP F_k=F_(h+k)$.
]

#proof[
  Use $Z=xi+Z_0$ for a standard Gaussian vector $Z_0$ in #xr("tilted-pair").
]
== Simultaneous laws <sec-commuting-cuts>

Use the closed cut $R_h^B (b;a)$ and the strict opposite cut
$ ⋁_(t> -b) R_(-h)^B (t;a). $
By #xr("ray-gap") and monotone continuity they have zero intersection modulo $B$. By the one-direction laws their sizes add to $m(a)$. They give complementary subspaces of $A(a) slash B$. Write $P_(h,b)$ for the projection onto the first along the second. This convention assigns a boundary atom to the first summand, and includes the zero direction.

#thm([Commuting directional projections],key:"projector-law")[
  At any fixed base $a$ all these projections commute. For each finite list of directions and thresholds, take intersections of the corresponding cuts or their specified complements. Their dimensions divided by $m(a)$ are the probabilities of the same systems of linear inequalities on $Z$ of law $nu_xi$. The complementary inequality is strict.
]

#proof[
  Take two directions. The four intersections for the alternatives at the two thresholds are in direct sum. To see this first group by the two complementary subspaces for the first threshold, then use the complementary subspaces for the second. Their dimensions add to $m(a)$ by #xr("tilted-pair") for the four sign choices, using increasing limits for strict inequalities. Indeed the four cells partition $E$. By strictness the sum fills the interval. Each projection is diagonal with entries zero or one on these four summands. This proves commutation.

  A finite list of these projections therefore splits the space into simultaneous zero and one subspaces. All pieces are distinguished since they are intersections. Refining the list refines the decomposition. To check the joint law for directions $h_1,...,h_l$, discard zero directions, truncate each filtration to $[-n,n]$ and round down on a mesh $1 slash n$. The rounded filtrations split simultaneously. Give each tuple of rounded values the mass of the corresponding summand divided by $m(a)$. These probability laws are tight, since every marginal is a rounding of a fixed probability law.

  Take any weakly convergent subsequence. For positive $t_i$ the distribution of $sum_i t_i X_i$ on the rounded tuples is the law of the corresponding iterated filtration sum. This follows on the simultaneous decomposition by adding weights. By #xr("sum-Lipschitz") and #xr("pair-limit") these laws converge to the law in direction $sum_i t_i h_i$, using #xr("tilted-pair") at each addition. Thus the subsequential limit has the prescribed marginals and the prescribed Laplace transform on the positive orthant. Its exponential moments are finite by Hölder's inequality on the marginals. By #xr("mgf-unique") it is the law of the indicated linear forms, and every subsequence has the same limit.

  At marginal continuity points the required intersections are limits of the rounded cells or their sums. The error for an intersection is bounded by the sum of the marginal masses in shrinking neighborhoods of the thresholds. For an arbitrary closed threshold take the limit from below through continuity points, and for a strict opposite threshold use increasing limits. The operations are continuous on this finite interval. This proves the assertion.
]

#rem([The scope of commutation])[
  We used one Euclidean family, including signs of all directions and all their sums. On the lattice of the parity example in #xr("sec-scalar-obstruction") each pair of binary questions can be handled by such a family. There is no single Euclidean family representing all three with their joint observation. The choice of the complementary projection is part of the argument.
]

#source[See project 11, #raw("P/M17294.w159699"), for the required normal law of compatible flags. Compare Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=102")[_An arithmetic system of measured subspaces_], Proposition 5.14. Here we retain the whole base label in the transform, allow a general measure in #link(<bottom-law>)[the integral hypothesis], and use the signed pair laws to prove simultaneous commutation.]

#problems[
#exercise([Changing the starting point])[
  At the ordinary bottom take $h$ of norm one and a base $a=(u h,c)$. Compute the normalized size at threshold zero and its derivative in $u$. Why is changing $c$ invisible?
]
#exercise([Atoms])[
  Under #link(<bottom-law>)[the integral hypothesis], allow $nu$ to charge a hyperplane. Determine the dimension of the intersection of the two closed opposite cuts at its threshold. Show that this intersection is the jump of the first cut, in the sense of a distinguished complement to its strict version.
]
]
