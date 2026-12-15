#import "style.typ": *

= Degrees of filtered objects <ch-volumes>

#intro[The rank determines the geometry of subspaces. An additional real coordinate on each step of a filtration produces a degree. We first study this operation in the abelian category of coefficients and then show how to recover the entire generated rank from degrees of integer matrices. The same operation applied to filtered lattices at a prime will lead to a global inequality.]

== Subobjects and quotient filtrations <sec-filtered-degree>

Let $V$ be an object of the category of #xr("abelian") or its invariant version. Its subobjects form a complete modular lattice of finite rank, by the interval description there. In this chapter the full rank $r(V)$ need not be one. A decreasing left-continuous exhaustive separated filtration $X$ of $V$ has an associated measure $mu_X$ of mass $r(V)$ defined by
$ mu_X ([t,infinity))=r(X(t)). $
Assume a finite first absolute moment and put
$ ardeg(V,X)=integral_RR t dif mu_X (t)
 =integral_RR (r(X(t))-r(V)bold(1)_(t<0)) dif t. $
The second equality follows by integrating positive and negative parts separately. We use square-integrable filtrations whenever distances are needed. For positive mass one can then apply #xr("fil-complete") after dividing the rank by $r(V)$.

On a subobject $S$ use $X(t) sect S$. For the quotient $q:V arrow.r V slash S$ use $q X(t)$. Both constructions preserve one-sided limits because rank distance contracts under intersection and quotient. For example $q X(t)$ corresponds to $X(t)+S$ in the interval above $S$.

#thm([Exactness of degree],key:"degree-exact")[
  The induced filtrations have finite first absolute moment and
  $ ardeg(V)=ardeg(S)+ardeg(V slash S). $
  The degree on subobjects of a fixed filtered object is supermodular,
  $ ardeg(S)+ardeg(T)<=ardeg(S+T)+ardeg(S sect T). $
  For independently sampled filtered objects the external product has a natural filtration with
  $ ardeg(V star W)=r(W)ardeg(V)+r(V)ardeg(W). $
]

#proof[
  Rank-nullity on the cuts gives the first identity even before integration. Above zero the integrands are nonnegative and below zero they are nonpositive, so each induced first absolute moment is bounded by that of the ambient object. For supermodularity apply modularity to $X(t) sect S$ and $X(t) sect T$. Their sum is contained in $X(t) sect (S+T)$ and their intersection is the cut on $S sect T$. The reference terms cancel.

  For finite filtrations define the cut of the product at $t$ by the sum of $V_i star W_j$ whose two weights add to at least $t$. Here and below subscripts denote increasing steps. By bi-exactness in #xr("external-tensor"), the quotient at each cell by its lower neighbors is the external product of the corresponding subquotients. Their ranks multiply and sum to $r(V)r(W)$. The argument of #xr("grid") gives the convolution of the two weight measures. Its first moment is the stated expression.

  For general filtrations define the cut by taking the meet, over $s<t$, of the sums of $X(a) star Y(b)$ with $a+b>=s$. This is left-continuous. To see its rank, first use a finite grid of thresholds on the two axes. The sum on that grid has rank the product measure of the union of rectangles $[a,infinity) times [b,infinity)$ with $a+b>=s$ on the grid, by the same argument. Every finite sum is bounded by the product measure of $u+v>=s$. Conversely rational grids exhaust the region $u+v>s$. Taking the meet as $s$ tends to $t$ from below therefore gives the mass of $u+v>=t$. The tail limits and the finite first absolute moment follow from convolution.
]

#defn([Slope],key:"slope")[
  For nonzero $V$ put $mu(V)=ardeg(V) slash r(V)$. A filtered object is semistable if every nonzero subobject with its induced filtration has slope at most $mu(V)$.
]

#prop([Recovering a filtration by maximization],key:"max-cut")[
  Fix $c in RR$. Among subobjects $S$ of $V$, the largest one maximizing $ardeg(S)-c r(S)$ is $X(c)$ and the smallest is $⋁_(t>c) X(t)$. The maximum is $integral (u-c)_+ dif mu_X (u)$.
]

#proof[
  Write the quantity to maximize as
  $ integral_c^infinity r(S sect X(t)) dif t
    - integral_(-infinity)^c (r(S)-r(S sect X(t))) dif t. $
  The first term is at most $integral_c^infinity r(X(t)) dif t$ and the second integral is nonnegative. Equality requires $S$ to contain the cuts above $c$ and be contained in the cuts below $c$, initially almost everywhere and hence at all strict thresholds by monotonicity. Left continuity gives the claim at $c$.
]

#cor([The slope filtration])[
  A nonzero object with just this one filtration is semistable precisely when all its mass has one weight. For a finite filtration the successive subquotients with the indicated weights give the Harder–Narasimhan filtration.
]

#proof[
  If the weights are not concentrated at the mean, the maximum in #xr("max-cut") at the mean is positive, so a subobject has larger slope. The converse is immediate. The successive subquotients of a finite flag have single weights in strictly decreasing order. The maximizing characterization recovers all breakpoints and cuts.
]

We have used only one real filtration. For an adelic object the slope must also account for the cost of placing a subobject in its integral lattices. In that setting the conclusion about semistability can change.

== Integer matrices and offsets <sec-J>

Fix a calibrated rank over $QQ$. A presentation $s=(V,x,beta)$ consists of an integer matrix of full row rank $m$, a flag $x_i$ on a common experiment and an offset $beta_i in RR$ for each column $v_i$. It is *anchored* if the list contains every standard column. Repeated and zero columns are permitted. A scalar shift by $c$ of a filtration moves its step of weight $a$ to weight $a+c$.

#defn([Degree of a presentation],key:"J")[
  Take the direct sum of the input filtrations shifted by the offsets. Its quotient by the linear map with matrix $V$ has cuts
  $ G_s (t)=sum_i v_i U(x_i,t-beta_i) subset.eq W^m. $
  Write its degree as
  $ J(s)=integral_RR (r(G_s (t))-m bold(1)_(t<0)) dif t. $
]

Here $v_i U$ is the image of the unary subspace $U$ under the column $v_i$. For $t>0$ the rank is bounded by the sum of the shifted upper tails. For $t<0$ the deficit is bounded by the sum of the lower tails of any basis of columns. These bounds give another direct proof of absolute integrability.

#prop([Elementary rules for $J$],key:"J-rules")[
  Block diagonal sums add. On the identity matrix $J=sum_i beta_i$, and adding $c$ to every offset adds $m c$. Invertible rational row changes and nonzero rational column scalings preserve the value, whenever stated for rational matrices. For a block upper triangular presentation one has
  $ J(mat(V,B;0,V')) >= J(V)+J(V'), $
  with the column data inherited from the diagonal blocks. Finally, on one sample,
  $ abs(J(V,x,beta)-J(V,y,gamma))
    <=sum_i (d(F_(x_i),F_(y_i))+abs(beta_i-gamma_i)). $
]

#proof[
  The first assertions follow from additivity, centering and the definition of translation. Row changes act by isomorphisms, and scalar column changes do not alter the images. At any cut, projection of the triangular image to its lower block is onto the lower image and the kernel contains the top image. For continuity change one summand at a time. The rank change in a sum is bounded by the rank distance of the changed subspaces by #xr("rank-calculus"). Now integrate using #xr("threshold-rel") and the fact that translating one filtration by $c$ has distance $abs(c)$ from it.
]

#prop([Adding a common independent experiment],key:"J-context")[
  Replacing every $x_i$ by $x_i ⊕ y$ for the same independent $y$ preserves $J$. Multiplying all heights of all flags and all offsets by $c>0$ multiplies $J$ by $c$.
]

#proof[
  By #xr("forced-sum") and the grid description, adding the independent filtration is the external filtered product with $(W,F_y)$. It commutes with taking the image by the original scalar matrix. For finite cuts this follows from exactness, distribution over sums and the matrix identity of #xr("external-tensor"). For general cuts use approximation as follows. Quantize all the filtrations at finite levels. Their midpoint sums converge by #xr("sum-Lipschitz"), and both quotient degrees converge by the integrated bound of #xr("J-rules"), which works for arbitrary square-integrable input filtrations. At every stage the new degree equals the old one plus $m$ times the mean of the quantized common filtration by #xr("degree-exact"). This last mean tends to zero. For scaling use #xr("forced-sum") on rays and substitute $t=c u$ in the integral.
]

#source[The source uses anchored systems in project 11, #raw("M64137.lean"), lines 100–109. The rank of the cut and its integrated degree are #raw("w104239") and #raw("w445076") in #raw("M17294.lean"), lines 22–32. Its normalization subtracts $m$ exactly on the negative half-line.]
== Convexity in the offsets <sec-J-convex>

Keep $V$ and the inputs fixed and abbreviate $j(beta)=J(V,x,beta)$. A subgradient at $beta$ is a vector $h$ such that
$ j(gamma) >= j(beta)+h dot (gamma-beta) quad "for every" gamma. $
The set of all such vectors is $partial j(beta)$. For a set $I$ of columns write $V_I$ for the submatrix of these columns.

#thm([Allocation of the degree],key:"J-convex")[
  The function $j$ is finite, convex and nondecreasing in every coordinate. Its subgradients form a nonempty compact convex set. Every $h in partial j(beta)$ satisfies
  $ h_i>=0, quad sum_i h_i=m, quad
       sum_(i in I) h_i<=rk_QQ (V_I) quad "for all" I. $
  In particular each $h_i<=1$.
]

#proof[
  First suppose the input filtrations have finite ranges. Use one index $e$ for every step of every column. Let $S_e$ be the image under that column of the step, and $c_e=a_e+beta_(i(e))$ its shifted weight. On subsets of the indices put $q(D)=r(sum_(e in D) S_e)$. This function is nondecreasing and submodular since the intersection of two sums contains the sum over the common indices. Its value on all indices is $m$.

  Order the indices by decreasing $c_e$. Assign to each its increase $u_e$ in the running value of $q$. Then
  $ u_e>=0, quad sum_e u_e=m, quad sum_(e in D) u_e<=q(D). $
  Indeed, deleting all indices outside $D$ can only increase the remaining successive increments by submodularity. The degree of the quotient filtration is $sum_e u_e c_e$ by telescoping the ranks at the jumps. This is the largest possible value among all $u$ obeying the three constraints. To see it, write $c$ as its minimum constant plus nonnegative multiples of the successive initial-segment indicators. The greedy choice attains the bound on each initial segment.

  The degree is therefore a maximum of affine functions in the offsets. Increasing all offsets of $I$ by $t>0$ increases the maximum by at most $t rk_QQ (V_I)$, since all step images in those columns together span an object of that rank. Quantize a general filtration and use #xr("J-rules") to pass to a uniform limit, retaining convexity and the increment bound. Monotonicity follows already from inclusion of the cuts.

  A finite convex function on the whole offset space admits a supporting affine function at every point by separation of its epigraph. Monotonicity forces the supporting vector to have nonnegative entries, by decreasing one coordinate. Simultaneous translation gives the sum condition, and the increment bounds give the remaining constraints. The defining inequalities make the subgradient set closed and convex, and the constraints give compactness.
]

#ex([Two equal columns])[
  If all input flags are zero the greedy order simply selects a basis of columns. Thus $J=max_B sum_(i in B) beta_i$ over nonsingular bases $B$. In particular if the matrix is a single row with entries $1,1$ the answer is $max(beta_1,beta_2)$. At equal offsets the entire interval of weights $(u,1-u)$, $0<=u<=1$, occurs. A rule committing in advance to one particular subgradient would lose information at a tie.
]

#prop([Two-column distance],key:"pair-J")[
  With one row $(1,1)$, inputs $x,y$ and offsets $0,t$, write $B_(x y) (t)$ for the degree. Then
  $ B_(x y) (t)-t &= D(F_x,F_y;t), \
  d(F_x,F_y)^2 &= 2 integral_0^infinity (B_(x y) (t)+B_(y x) (t)-2t) dif t. $
  When the pair law is Gaussian, in particular on a common chain in #xr("normal"), the first quantity is $bb(E)(d Z-t)_+$ with $d=d(F_x,F_y)$ and $Z$ standard normal.
]

#proof[
  By modularity the rank of the sum at level $s$ is the probability that $max(u,v+t)>=s$ under the pair law. Hence the degree is the mean of this maximum. Subtract $v+t$ and use centering and #xr("threshold-rel"). In the Gaussian case $u-v$ has the law of $d Z$.
]

== Recovering ranks by differentiation <sec-J-derivative>

One might expect integration to destroy the individual cut information. A variable lower limit restores it. It is enough to use only standard columns for this purpose.

#thm([Reconstruction from scalar degrees],key:"J-recovers")[
  The collection of all values of $J$ on anchored integer presentations determines the completed lattices generated by the labeled cuts, their categories of subquotients, the invariant categories, the metric cones and the external product, up to the unique identifications of ranked lattices fixing all labels and linear operations.
]

#proof[
  Let $M$ have $m$ rows and prescribe a height $a_i$ for each column. Clear denominators by #xr("eliminate"). Adjoin all the standard columns with zero flag and a common offset $u$. Give the original columns offsets $-a_i$. Set
  $ q(t)=r(sum_i M_i U(x_i,t+a_i)), quad
    B(u)=J([I ∣ M],(0,x),(u,-a)). $
  The standard columns make the rank $m$ up to and including $u$, and vanish above. Consequently
  $ B(u)=m u+integral_u^infinity q(t) dif t, quad
    q(0)=m-B'_- (0). $
  Here $B'_- (0)$ denotes the left derivative, obtained by taking $(B(0)-B(-h)) slash h$ as $h$ decreases to zero. The left continuity of $q$ follows by #xr("rank-calculus") and the left continuity of each cut in rank distance. Using a right derivative instead would mishandle a jump at zero.

  This recovers all image ranks. By #xr("eliminate") each linear question now has a determined rank, so all rank distances are determined as well. The unique isometry fixing the dense family of labeled questions preserves the finite operations by continuity. It commutes with sample refinements, hence also with the universal group action and taking fixed subspaces. The graph categories and all subsequent constructions in the assertion are defined from these operations and limits.
]

The statement concerns the part generated by the cuts. It does not recover extra subspaces in a larger ambient model or the particular representing vector space in #xr("realization").

#cor([A topological form])[
  On the compact space in #xr("rank-compactness") over $QQ$, the map from a rank to all its anchored degrees is a homeomorphism onto its image in the product topology.
]

#proof[
  For fixed presentation all the integrands converge pointwise under convergence of ranks. They have uniform integrable tail bounds by the common Gaussian marginals. On a bounded interval the ranks of the cuts are decreasing, and the integrals can be uniformly approximated by sums on a finite grid, with error at most the mesh times $m$. This proves continuity also for nets. The map is injective by #xr("J-recovers"), and a continuous injection from a compact space into a Hausdorff space is a homeomorphism onto its image.
]

#source[The two-column formula is the field #raw("pair") of #raw("M64137.w887255"). Comparisons of numerical degrees with generating filtered spaces use #raw("M24562.v208099") and #raw("M59794.w887255.v153612"). #xr("J-recovers") proves uniqueness on a generated realization. Producing a realization starting only from scalar axioms is a further existence question.]

#exercises()

#exercise([A derivative at an atom])[
  Take $M=(1)$ and $x=0$, $a=0$ in #xr("J-recovers"). Calculate both one-sided derivatives explicitly. Repeat with positive energy and a Gaussian marginal.
]

#exercise([Normal density])[
  For a Gaussian pair with $d>0$ express $B_(x y) (t)$ and its first two derivatives using the standard normal density and distribution function. Recover $d$ just from $B_(x y) (0)$.
]

#exercise([Scalar extension])[
  For a matrix over a number field expand every coefficient in a rational basis acting by multiplication, repeating each input and offset on the resulting block. Prove the degree version of #xr("rank-extension"), including independence of the chosen basis.
]
