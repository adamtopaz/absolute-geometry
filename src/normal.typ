#import "style.typ": *

= Why Gaussian laws appear <ch-normal>

#intro[The original samples are finite and their probabilities rational. Where could a continuous normal law enter? The law in question is the distribution of weights in a linear filtration. Independence turns twice the midpoint into convolution of laws. A symmetry under repeating an experiment then determines the law on every chain.]

== Independent sums <sec-convolution>

On the independent product of two samples take filtrations $X,X'$ from the first sample and $Y,Y'$ from the second. We assume #xr("independent-rank"), using either completed or invariant lattices. It follows at once that $mu_(X Y)=mu_X tensor mu_Y$. We also need the relative position of the sums.

#thm([Convolution of relative positions],key:"convolution")[
  For the ordinary convolution of probability measures on $RR^2$,
  $ mu_(X joinP Y,X' joinP Y')=mu_(X X') * mu_(Y Y'). $
  If $av(X)=av(X')$, then
  $ d(X joinP Y,X' joinP Y')^2=d(X,X')^2+d(Y,Y')^2. $
]

#proof[
  First take finite filtrations. Use $E_i$ for the cells of the grid of $X,X'$, where $i$ is a pair of indices, and write $E_i^-$ for the sum of the strictly earlier cells in the product order. Thus $m_i=r(E_i)-r(E_i^-)$. Use $F_j,F_j^-,n_j$ for the second grid. On the four-index product put $G_(i j)=E_i sect F_j$.

  Adjoin cells in a linear extension of the order. Before adjoining $G_(i j)$ the sum already contains
  $ (E_i^- sect F_j)+(E_i sect F_j^-). $
  Indeed on independent samples, intersection with a space on one side distributes over sums on the other by #xr("external-tensor") in arity one. The displayed summands meet in $E_i^- sect F_j^-$. By independence and modularity the rank increment is at most
  $ (r(E_i)-r(E_i^-))(r(F_j)-r(F_j^-))=m_i n_j. $
  These bounds sum to one, and the final sum is $W$, so all increments attain the bounds. As in #xr("grid"), downward closed sets of cells have the indicated ranks and their intersections correspond to intersections of spaces.

  On a cell with weight pairs $(a,a')$ and $(b,b')$ the two scores are $a+b$ and $a'+b'$. To see that these give the stated sums, observe that a cut of $X joinP Y$ uses all $X_s sect Y_t$ whose weights add to at least the threshold. In our four-index grid each such cell uses the largest possible indices for $X'$ and $Y'$ and includes all their predecessors. Thus the first score gives precisely this cut. The other score works in the same way. Their joint law is the required convolution.

  Approximate each input by finite filtrations. The sums converge by #xr("sum-Lipschitz") and the pair laws converge weakly by #xr("pair-limit"). Convolution preserves weak convergence by the product-measure theorem and continuity of addition. Expanding the squared difference under the product law gives the last formula, since the mixed term is $2(av(X)-av(X'))(av(Y)-av(Y'))$.
]

For a finite list of independent blocks the same conclusion follows by induction. On such inputs $joinP$ is associative. For finite filtrations both orders give the sum of all triple intersections with total score at least the threshold, by the distributivity on independent blocks just used. Then pass to limits. This is a restricted associativity statement in view of #xr("sec-grid-interp").

#source[Compare project 11, #raw("M69452.lean"), lines 141–148, theorems #raw("w693026") and #raw("w274476"). Multiplication of ranks only for the generating unary steps would leave the distribution over sums in the four-index argument unjustified.]

== From observation flags to linear flags <sec-calibration>

For observation flags write $x ⊕ y$ for the simultaneous observation on independent samples, as in #xr("flag-energy"). A step $U(x,a)$ is now viewed in its completed lattice. Denote the resulting family by $F_x$.

#defn([Entropy calibration],key:"calibration")[
  A rank is calibrated if it is independent and satisfies the following conditions.
  + Each $F_x$ is a square-integrable filtration of mean zero. On a common chain of observations,
    $ ⟨F_x,F_y⟩ = integral_0^infinity l_x (h) l_y (h) dif h. $
  + For flags on independent samples, after pullback to the product,
    $ d(F_(x ⊕ y),F_x)^2=e(y). $
]

In particular $norm(F_x)^2=e(x)$, and $F_0=0$. We have imposed only means, second moments, and a law for the distance incurred by forgetting independent information. This does not specify a distribution in advance.

#prop([The sum is forced],key:"forced-sum")[
  A calibrated rank satisfies
  $ F_(x ⊕ y)=F_x joinP F_y. $
  Conversely, in the presence of the other assumptions, this formula implies the forgetting condition. A common chain cone of #xr("sec-observation-flags") maps isometrically to a convex subset of $Filt(W)$, and $F_(c x)=c F_x$ for $c>=0$.
]

#proof[
  Put $P=F_x$, $Q=F_y$, $S=F_(x ⊕ y)$ and $u=e(x)$, $v=e(y)$. By independence the pair $P,Q$ has product law, so $d(P,Q)^2=u+v$. Also
  $ norm(S)^2=u+v, quad d(S,P)^2=v, quad d(S,Q)^2=u. $
  Apply #xr("cat0") to the midpoint of $0,S$ with test points $P$ and $Q$. Its squared distance from each is at most $(u+v) slash 4$. The triangle inequality forces this point to be the unique midpoint of $P,Q$. Thus $S=P joinP Q$. The converse follows from #xr("convolution") with the second filtration on the second sample zero.

  On a common chain, calibration identifies all distances with those of the Euclidean cone of #xr("flag-energy"). The image of a straight segment is a geodesic, hence the unique one. Apply this to a ray through zero for the scaling assertion.
]

#cor([Information bounds for an arbitrary pair],key:"pair-bounds")[
  Write $P=F_(u(X))$ and $Q=F_(u(Y))$ for observations of a common sample. For any $T$ determined by both,
  $ (sqrt(H(X))-sqrt(H(Y)))^2 <= d(P,Q)^2 <= H(X,Y)-H(T), $
  $ ⟨P,Q⟩ >= frac(H(X)+H(Y)-H(X,Y)+H(T),2). $
]

#proof[
  The lower metric bound is the reverse triangle inequality. Since the map is isometric on chain cones, it is nonexpanding for their path metric. Apply #xr("conditional-distance") and polarize.
]

In particular independence is equivalent to vanishing of the pairing of these two observations. One direction follows from product laws and centering. For the other take $T$ constant and use the strict equality condition of #xr("maximum-ent"). The pairing has not been identified with mutual information on other pairs.

== Two copies and a change of scale <sec-two-copies>

For a pair of flags $x,y$ on the same sample take two independent copies of the entire sample. Write $x^([2])=x ⊕ x$ and $y^([2])=y ⊕ y$, using the same pair of copies for both flags.

#defn([Repetition symmetry],key:"repetition")[
  A calibrated rank has repetition symmetry on chains if, whenever $x,y$ are supported on a common chain, the joint law of $F_(x^([2])),F_(y^([2]))$ is the image of the joint law of $F_x,F_y$ under $(u,v) |-> (sqrt(2)u,sqrt(2)v)$.
]

#thm([Gaussian rigidity],key:"normal")[
  Repetition symmetry on chains is equivalent to the following assertion for a calibrated rank. For every pair $x,y$ on a chain, their realized pair law is a centered Gaussian with covariance
  $ Sigma=mat(e(x),⟨F_x,F_y⟩;⟨F_x,F_y⟩,e(y)). $
  The covariance may be singular. In particular
  $ r(U(x,a))=Prob(sqrt(e(x)) Z>=a) $
  for a standard normal variable $Z$.
]

#proof[
  Put $mu=mu_(F_x F_y)$. By #xr("forced-sum") and #xr("convolution") the law for the doubled experiment is $mu * mu$. Its characteristic function therefore gives
  $ phi(t)=phi(t slash sqrt(2))^2, quad t in RR^2. $
  Finite second moments and centering give, for fixed $t$,
  $ phi(s t)=1-frac(s^2,2)t^top Sigma t+o(s^2) quad "as" s arrow.r 0. $
  This follows by dominated convergence for the second derivative. Iterating the previous identity yields
  $ phi(t)=lim_(j arrow.r infinity) phi(2^(-j slash 2)t)^(2^j)
       =exp(-frac(1,2)t^top Sigma t). $
  This identifies the law, with no nonsingularity assumption. Conversely the doubled flags on a common chain again lie on a common chain, obtained by taking two copies of each partition simultaneously. Its successive entropy increments double. Thus the covariance doubles, which gives the required scaling of Gaussian laws.
]

For clarity, choose real $p,q,r$ with
$ p^2=e(x), quad p q=⟨F_x,F_y⟩, quad q^2+r^2=e(y). $
Then for independent standard normals $Z_1,Z_2$ the joint upper tail is
$ r(U(x,a) sect U(y,b))
  =Prob(p Z_1>=a, q Z_1+r Z_2>=b). $
This formula also works for the zero flag. Closed upper rays matter there because the marginal is a point mass.

#source[This is the law #raw("w159699") in #raw("M17294.lean") with #raw("w585380") of #raw("M64137.lean"). The initial object of the source requires it on chains. A later object, #raw("w058570") in #raw("M35644.lean"), requires a Gaussian relative position for every pair, with unspecified off-chain covariance. These are different requirements.]

#exercises()

#exercise([Failure of a common classical realization])[
  In a model satisfying #xr("calibration"), let $X,Y$ be independent fair bits and $Z=X+Y$ modulo two. Show that the three image filtrations are pairwise orthogonal and that the midpoint of each pair is the same point. Deduce that they cannot lie in a common Euclidean flat.
]

#exercise([Testing one marginal])[
  For $x$ nonconstant compute $r(U(x,0))$. Show that any two distinct cuts have different ranks. Explain why a single finite-dimensional model with ranks given by normalized dimensions cannot satisfy #xr("normal").
]

#exercise([One direction at a time])[
  Suppose a pair law of finite second moments has repetition symmetry for all of its projections on lines of rational slope. Prove that the law is Gaussian. Which part of this reasoning is needed if only the two coordinate projections are known?
]
