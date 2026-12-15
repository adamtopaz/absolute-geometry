#import "style.typ": *

= The metric of linear filtrations <ch-filtration>

#intro[Each pair of filtrations of a ranked object defines a probability law. For three filtrations there may be no compatible joint law. The metric nevertheless satisfies a stronger form of the triangle inequality, obtained by comparing a third filtration with the rectangular array attached to the first two. This is the geometric reason to use a modular lattice.]

== Relative position of two filtrations <sec-grid>

Fix a complete ranked lattice of subobjects of $W$ as in #xr("lattice-complete"), with $r(W)=1$. For now use finite chains
$ 0=X_0 subset.neq X_1 subset.neq dots subset.neq X_m=W $
and real weights $a_1>dots>a_m$. The filtration $X(s)$ at $s$ is the largest $X_i$ with $a_i>=s$, or zero when none qualifies. This is a decreasing left-continuous family. It is important to distinguish its subspaces from the partitions of the original observation flag.

For $Y$ with steps $Y_j$ and weights $b_j$, put $E_(i j)=X_i sect Y_j$. The matrix of relative positions is
$ m_(i j)= r(E_(i j))-r(E_(i-1,j))-r(E_(i,j-1))+r(E_(i-1,j-1)). $
By modularity this is the rank of $E_(i j)$ modulo the sum of its two lower neighbors. The numbers are nonnegative, with row sums $r(X_i)-r(X_(i-1))$ and column sums $r(Y_j)-r(Y_(j-1))$.

#lem([The grid],key:"grid")[
  Use the product order on pairs of positive indices. For a downward closed set $I$ put $E(I)=sum_((i,j) in I) E_(i j)$. Then
  $ r(E(I))=sum_((i,j) in I) m_(i j). $
  For downward closed sets, union gives sum and intersection gives intersection of subspaces.
]

#proof[
  Insert the cells in any linear extension of the order. When $E_(i j)$ is inserted, both lower neighbors are already present. Its rank increment is at most $m_(i j)$. At the end the sum is $W$ and the bounds telescope to one, so all bounds are equalities. We can start the linear extension with $I$, proving the rank formula. Union gives sum by definition. For intersection one inclusion is clear, and the rank formula and modularity show equality of ranks.
]

Place mass $m_(i j)$ at $(a_i,b_j)$ to form $mu_(X Y)$. Its marginal laws $mu_X,mu_Y$ depend only on the indicated filtrations. With coordinates $(u,v)$ one has
$ mu_(X Y) braces(u>=s,v>=t)=r(X(s) sect Y(t)). $
Define the mean, squared norm, pairing and distance by
$ av(X)&=integral u dif mu_X, quad norm(X)^2=integral u^2 dif mu_X, \
  ⟨X,Y⟩&=integral u v dif mu_(X Y), quad
  d(X,Y)^2=integral (u-v)^2 dif mu_(X Y). $
A scalar filtration of weight $a$ has just the one step $W$ at $a$. In particular $0$ denotes the scalar filtration of weight zero.

#ex([Why pair laws suffice and joint laws may fail])[
  Use three distinct lines in a two-dimensional space with rank one half on a line. For each line take the two weights one and zero, with the higher weight on the line. The three individual probabilities of weight one are each one half. Every pair has probability zero of two ones. No joint law could have three pairwise disjoint events of probability one half.
]

#prop([Threshold identities],key:"threshold-rel")[
  For every $t in RR$ one has
  $ D(X,Y;t)&:=integral_RR delta(X(a),Y(a-t)) dif a \
       &=integral (u-v-t)_+ dif mu_(X Y). $
  Consequently
  $ integral_RR rho(X(a),Y(a)) dif a &= integral abs(u-v) dif mu_(X Y) <= d(X,Y), \
    d(X,Y)^2 &= 2 integral_0^infinity (D(X,Y;t)+D(Y,X;t)) dif t. $
]

#proof[
  The first integrand is the probability of $u>=a$ and $v<a-t$. Its integral in $a$ is the expected length of $(v+t,u]$, interpreted as empty if $u<=v+t$. For the next identities use both orientations at zero and Cauchy–Schwarz, then integrate in $t>=0$. In particular distance zero forces equality of the filtrations by left continuity.
]

== Interpolating the weights <sec-grid-interp>

Any array of scores $c_(i j)$ decreasing in both indices defines a filtration by taking $E(I_s)$ for $I_s=braces((i,j):c_(i j)>=s)$. By #xr("grid") the joint law of two such weightings comes from the single array of masses $m_(i j)$. The two original filtrations have scores $a_i$ and $b_j$. Denote the weighting $a_i+b_j$ by $X joinP Y$. For $0<=t<=1$ put
$ M_t=(1-t)X joinP t Y. $
Here multiplication by a nonnegative real scales every weight. The grid proves
$ d(M_s,M_t)&=abs(s-t) d(X,Y), \
  norm(M_t)^2&=(1-t)norm(X)^2+t norm(Y)^2-t(1-t)d(X,Y)^2. $

#ex([Two distinct lines])[
  Use a plane with weights $a_1>a_2$ and $b_1>b_2$ on two distinct lines and their ambient space. The diagonal entries of the grid vanish. The sum has weights $a_1+b_2$ and $a_2+b_1$ with equal mass. If the two differences are equal the sum is a scalar filtration. In particular $joinP$ is not generally associative, as one sees by taking three distinct lines all with weights one and zero and adding the first two or the last two first.
]

== A third filtration and curvature <sec-grid-CAT>

#lem([A supermodular comparison],key:"supermodular")[
  For a fixed subspace $U$ put $f(I)=r(E(I) sect U)$. In order of decreasing score $c$, add cells one at a time, breaking ties by a linear extension of the cell order. Let $L_f (c)$ be the sum of the scores times the corresponding increments of $f$. This is well defined and concave in the decreasing array $c$.
]

#proof[
  By #xr("grid") and modularity,
  $ f(I union J)+f(I sect J)>=f(I)+f(J). $
  Indeed the intersection of $E(I)$ and $E(J)$ is $E(I sect J)$, while the sum of their intersections with $U$ is contained in $E(I union J) sect U$. Thus the increment of $f$ on adjoining a cell to an ideal can only increase if we first enlarge that ideal, provided the cell is still absent and both additions are allowed.

  For any linear extension let $d_i$ be its increments, writing a single index for a cell. On any downward closed $I$, $sum_(i in I)d_i>=f(I)$. Delete the cells outside $I$ from the extension. The retained increments can only decrease, and their new sum is $f(I)$. The total on the whole grid is fixed. Expand $c$ as its minimum constant plus nonnegative multiples of the indicators of its successive upper level sets. It follows that $sum_i c_i d_i$ is smallest for an order by decreasing score, since every upper level set is then an initial segment. All tie choices give the same value. The minimum of these linear forms is concave.
]

#thm([Nonpositive curvature],key:"cat0")[
  The function $d$ is a metric on finite linear filtrations. The interpolation $M_t$ is the unique geodesic from $X$ to $Y$ and
  $ d(M_t,Z)^2 <= (1-t)d(X,Z)^2+t d(Y,Z)^2-t(1-t)d(X,Y)^2. $
  In particular the space is CAT(0).
]

#proof[
  Write $Z$ with increasing steps $Z_j$ and decreasing weights $z_1>dots>z_l$. For any scoring $c$ denote its filtration by $C$. For $f_j (I)=r(E(I) sect Z_j)$, telescoping the weights of $Z$ in the pair law gives
  $ ⟨C,Z⟩ = z_l av(C) + sum_(j<l) (z_j-z_(j+1)) L_(f_j) (c). $
  Indeed, $L_(f_j)$ is the integral of the score on the event where the $Z$-weight is at least $z_j$. The mean is linear in $c$, and all the other coefficients are positive. Apply #xr("supermodular") to the interpolated score to obtain
  $ ⟨M_t,Z⟩ >= (1-t)⟨X,Z⟩+t⟨Y,Z⟩. $
  Subtract twice this pairing from the squared norm identity in #xr("sec-grid-interp") and add $norm(Z)^2$.

  To deduce the triangle inequality, use nonnegativity of the left side with $t=d(X,Z) slash (d(X,Z)+d(Y,Z))$ when neither distance is zero. Rearrangement gives $d(X,Y)<=d(X,Z)+d(Y,Z)$. The zero cases follow by separation from #xr("threshold-rel"). The grid already gives a constant-speed geodesic. Substituting any point at the same parameter on another such geodesic for $Z$ makes the right side zero and gives uniqueness.
]

#cor([Convexity of distance],key:"sum-Lipschitz")[
  For geodesics $X_t,Y_t$ the distance $d(X_t,Y_t)$ is convex. In particular
  $ d(X joinP Y,X' joinP Y') <= d(X,X')+d(Y,Y'). $
]

#proof[
  First compare geodesics with a common starting point $A$ and endpoints $B,C$. Apply #xr("cat0") along $A B$ with test point on $A C$ at parameter $t$, then along $A C$ with test point $B$. The terms involving $d(A,B)$ and $d(A,C)$ cancel and the squared distance is at most $t^2 d(B,C)^2$. For two geodesics with arbitrary endpoints use the intermediate geodesic joining the first starting point to the second endpoint and apply the triangle inequality. Restrict to any subinterval to obtain convexity. Twice the midpoint gives the displayed estimate.
]
== Completion and unbounded weights <sec-complete-filtration>

#defn([Square-integrable filtration],key:"L2-filtration")[
  A filtration $X$ on $W$ is a decreasing function with
  $ X(a)= ⋀_(b<a) X(b), quad ⋁_a X(a)=W, quad ⋀_a X(a)=0. $
  It is square-integrable if
  $ 2 integral_0^infinity a r(X(a)) dif a
   +2 integral_(-infinity)^0 (-a)(1-r(X(a))) dif a < infinity. $
  Write $Filt(W)$ for the set of such filtrations.
]

The function $r(X(a))$ is the closed upper tail of a probability law $mu_X$. This follows from #xr("lattice-complete") applied to monotone sequences of thresholds. The last displayed expression is its second moment by integrating the positive and negative halves separately. For two such filtrations the joint upper tail $r(X(a) sect Y(b))$ is also a probability law. Indeed its rectangle increments are nonnegative by the grid calculation on any finite set of cuts, and it has the required one-sided continuity and limits. This is the elementary distribution-function construction of a measure on the plane.

#thm([The complete cone],key:"fil-complete")[
  With the distance given by the pair laws, $Filt(W)$ is the metric completion of the finite filtrations. The curvature inequality, #xr("threshold-rel") and #xr("sum-Lipschitz") hold on the completion.
]

#proof[
  Clip the weights to a bounded interval and round down to a uniform mesh with endpoints on the mesh. The associated finite filtration is given by cuts of $X$, since inverse images of closed upper rays under this rounding are closed upper rays, empty or full. The pair law of two such approximations is the pushforward of the original pair law by the two rounding functions. By dominated convergence with increasing clipping bounds and decreasing mesh, their squared distances tend to the original squared distance. Thus the triangle inequality persists. The integral proof of #xr("threshold-rel") still applies by Tonelli's theorem. Equality almost everywhere of the cuts implies equality everywhere by left continuity. This proves separation and the approximations prove density.

  From any Cauchy sequence take a subsequence $X_j$ with summable successive distances. The integrated rank distance in #xr("threshold-rel") shows that for almost every threshold $a$ the sequence $X_j (a)$ is Cauchy in $rho$. The limits are decreasing on a dense set of full measure, since the order is closed. Extend them by left limits to all thresholds. The extension can change an existing value only at a jump of the monotone rank function, hence at most countably often. The norms of the sequence are bounded, so Chebyshev's inequality gives the required end limits for the rank. Strictness of rank gives the corresponding limits of the subspaces. The second moment of the resulting filtration $X$ is finite by Fatou's lemma.

  At a continuity point of the limiting rank tail, squeeze the cuts of the sequence between cuts at two nearby good thresholds. The distance between comparable cuts equals the difference of their ranks, so $X_j (a)$ converges there to $X(a)$ in $rho$. Consequently the joint laws with any fixed $Y$ converge weakly, by convergence of the upper tails at marginal continuity points. Integrate the bounded continuous truncations of $(u-v)^2$ and take their increasing limit to get
  $ d(X,Y)^2<=liminf_j d(X_j,Y)^2. $
  Take $Y$ successively in the original Cauchy sequence to obtain convergence to $X$. Finally #xr("sum-Lipschitz") extends the midpoint operation continuously, and the curvature inequality passes to limits.
]

#prop([Control of a single cut],key:"single-cut")[
  For $h>0$ one has
  $ rho(X(a),Y(a)) <= mu_X ([a-h,a+h])+d(X,Y)^2 slash h^2. $
  Thus metric convergence gives convergence of the cuts at continuity points of the limiting marginal. For a family with densities bounded by $B$ this gives the uniform estimate $2 B h+d^2 slash h^2$.
]

#proof[
  Under the pair law the rank distance is the probability that exactly one coordinate reaches the threshold. Such a pair has either $abs(u-a)<=h$ or $abs(u-v)>h$. Apply Chebyshev's inequality.
]

#cor([Continuity of relative position],key:"pair-limit")[
  If $X_j arrow.r X$ and $Y_j arrow.r Y$ in the metric, then $mu_(X_j Y_j)$ converges weakly to $mu_(X Y)$. Both second moments converge as well.
]
#proof[
  Apply #xr("single-cut") at marginal continuity thresholds and continuity of intersection and rank. The upper tails determine weak convergence. The norms converge by the triangle inequality.
]

#source[The conditions in #xr("L2-filtration") are those of #raw("w560912") in project 11, #raw("M81685.lean"), lines 13–21. Its functions #raw("w282760") and #raw("w823143") at the end of that file use the directed integral and the distance formula of #xr("threshold-rel"). This verifies the metric convention including the factor two.]

#problems[

#exercise([A Euclidean factor])[
  Adding a scalar weight $b$ to $X$ gives $X[b](a)=X(a-b)$. Show that $Filt(W)$ is isometric to the product of $RR$ and its centered subspace by sending $X$ to its mean and its translate of mean zero.
]

#exercise([The three-line obstruction])[
  For three distinct lines as in #xr("sec-grid"), compute the pairwise distances, the sum of each pair and the barycenter minimizing the sum of the three squared distances.
]

#exercise([Stability exponent])[
  Optimize the bound of #xr("single-cut") in $h$. Construct two correlated random variables of bounded marginal density for which the order $d^(2 slash 3)$ of the probability of crossing a fixed threshold is attained as $d arrow.r 0$.
]
]
