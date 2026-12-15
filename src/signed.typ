#import "style.typ": *

= Signed observation flags <ch-signed>

#intro[The entropy of an observation is nonnegative. The time at which we place an increment of entropy need have no prescribed sign. Allowing a negative time requires us to say what is already observed at time zero. This changes the natural maps of samples, and it changes the problem of realizing a flag by a linear filtration.]

== The full observation as origin for translation <sec-signed-flags>

Use the independent uniform coordinates of #xr("sec-universal-stream"). On $U_I$ take a chain
$ 0=X_0 ≺ X_1 ≺ dots ≺ X_k=1_I $
ending at the full observation. Write $b_i=H(X_i)-H(X_(i-1))$. A *signed flag* has weights $t_1>=dots>=t_k$ in $RR$. At level $s$ it gives the last observation with $t_i>=s$, or the constant observation when there is none. As usual a partition between equal weights may be deleted. On the empty block take just the zero flag. Write
$ e(x)=sum_i b_i t_i^2, quad (x,y)_I=sum_i b_i t_i t'_i $
for the energy and the pairing on one chain. We use a common refinement of the lists of steps whenever their partitions are comparable. The original positive flags occur by assigning time zero to any unlisted final increments.

Write $x+c 1_I$ for addition of $c$ to every time. This translates observation levels on the block, an operation different from adding a scalar to the weights of a *linear* filtration. In particular, for the observation flag with every time one we use the notation $1_I$ as well.

For disjoint blocks $I,I'$ take $x ⊕ y$ by joint observation at every level. Extend from $I$ to $I union I'$ by $x ⊕ 0$. Above zero it observes just $x$. At nonpositive levels it observes $x$ together with the whole new block. Energy adds, since each entropy increment of the product is the sum of the increments at that time. A finite block permutation acts after enlarging the block to contain its support. Extending by zero and taking products are associative, so this gives an action of $G$ on the union of the signed flags.

#ex([The role of the complementary sample])[
  Put time $-1$ on a single fair bit $a$, and extend to a pair $a,b$. At zero one observes $b$. The permutation $(a,b) |-> (a,a+b " mod " 2)$ fixes the projection to $a$ and changes this observation. It can use a fresh $b$ outside any prescribed finite block. Thus the signed flag need not have an open stabilizer for the topology of #xr("sec-universal-stream"). For signed flags we use specified product decompositions and block permutations. Treating extension by zero as pullback along an arbitrary sample map would lose the choice of the complementary sample.
]

#source[In project 11, #raw("M64137.lean"), #raw("w892331") describes the same data as equivalence relations on the infinite product. At a positive level the relation is read on the block alone. At a nonpositive level it also requires equality off the block. Removing that last requirement gives the block observation #raw("v377247"). The two cases in #raw("add") express the single joint observation on a disjoint union of supports. The time translation is #raw("lift").]

== Taking the common lift to infinity <sec-lift-limit>

Fix an arithmetic rank on positive flags with Gaussian laws on chains. For any finite presentation $s=(V,x,beta)$ on signed flags choose a common block $I$. For $a$ sufficiently large the labels
$ x_i^a=x_i+a 1_I $
are positive. Denote the resulting presentation by $s^a$. Write $J_a (s)=J(s^a)$ and $f_(p,a) (s)=f_p (s^a)$.

#thm([The degree of a signed presentation],key:"signed-limit")[
  The limits
  $ j(s)=lim_(a arrow.r infinity) J_a (s), quad
    g_p (s)=lim_(a arrow.r infinity) f_(p,a) (s) $
  exist and are independent of the common block. They satisfy the matrix laws of #xr("local-laws") with $g_p<=j$, the trivial-valuation multiplier rule for $j$, and the adelic entropy bound computed with $j$. The functions are invariant under a common time translation on a block, under block permutations, and under adjoining the same independent signed flag to every input. Simultaneous positive dilation of the times and offsets scales $j$ by the same factor.
]

#proof[
  On enlarging the block, each lifted input acquires the same independent positive flag of time $a$ on the added coordinates. The context law gives independence of the block. Adjoining a common independent signed flag likewise adjoins its positive lift. The permutation assertion follows in a common larger block.

  On a fixed block put $T=F_(1_I)$. By #xr("forced-sum") on the common chain of $x_i^a$ and $1_I$,
  $ F_(x_i^(a+t))=F_(x_i^a) joinP t T quad (t>=0). $
  The observation on the right is formed by adding the two time lists inside a chain cone. Equivalently the sum is twice the midpoint in that cone. Hence $J_a$ decreases by #xr("common-sum"). It is bounded below by the offsets of the standard columns. The same bound holds for $f_(p,a)$, which is at most $J_a$.

  We verify that $f_(p,a)$ is convex as a function of $a$. The paths $a |-> F_(x_i^a)$ on the positive half of the translated chain are geodesics of speed $sqrt(H(1_I))$. By #xr("pair-exact") the corresponding paths $A_(x_i^a) [beta_i]$ in the local space are geodesics as well. Taking an anchored matrix image of points at parameter $lambda$ on these paths gives a subobject of the geodesic interpolant of the two endpoint images. In fact the intersection of the two shifted input lattices in #xr("local-CAT") maps into the intersection of the two shifted output lattices. Taking sums gives the inclusion. For unbounded endpoints the same argument applies by clipping, as detailed below. Since degree is affine on the output geodesic, this proves convexity. A convex function bounded above on a half-line is nonincreasing, so both limits exist.

  To justify the inclusion with unbounded inputs, clip all endpoint lattices at $±M$. The input interpolants of the clippings converge in quadratic distance and thus in length distance. All endpoint images and images of interpolants converge at least in length distance, since each change is bounded by the length distance of the changed input by #xr("rel-profile"). For the clipped endpoint images we may also pass to quadratic distance. Indeed their upper excesses over $O_t$, $t>=0$, are bounded by the sum of those of the inputs, and their lower deficits relative to $O_(-t)$ by the sum for the selected standard inputs. The bounds for clipped inputs are dominated by the original tails. These integrable bounds give uniform control of the quadratic distance to further clippings by the two directed estimates in #xr("local-CAT"). On a fixed bounded interval, quadratic distance squared is bounded by length distance times the width. This proves quadratic convergence of the output endpoints and hence of their interpolants.

  Translating all times by the same constant on $I$ changes only the parameter $a$. For dilation by $u>0$, lifting after dilation by $a$ amounts to dilating the lift by $a slash u$. All the stated matrix identities and inequalities pass to the limit, as the lifted labels still satisfy each required equality of labels. For the entropy bound choose maximizing row laws at the positive lifts and pass to a convergent subsequence. For every offset vector the supporting inequality passes to the limit, since all the corresponding degrees converge. The row objective is continuous, and the resulting bound holds first on every finite set of primes, then on their supremum.
]

One can construct $j$ even when only the real calibrated rank is given. Its decrease uses just #xr("common-sum"). Below we keep the arithmetic data in order to obtain the same signed labels at every prime.

== The linear flags of signed observations <sec-signed-realization>

#thm([Signed realization],key:"signed-rank")[
  There is a unique generated rational rank on the signed labels with degrees $j$. It is preserved by block extensions and permutations. The weight of $F_x$ is centered Gaussian of variance $e(x)$. Two flags on a common chain have a Gaussian pair law with covariance $(x,y)_I$. On a common block,
  $ F_(x+c 1_I)&=F_x joinP c F_(1_I) quad (c>=0), \
    d(F_(x+c 1_I),F_(y+c 1_I))&=d(F_x,F_y) quad (c in RR). $
  Here and below $F$ denotes the new realization when applied to signed flags.
]

#proof[
  If $x,y$ lie on one chain, the two positive lifts on that chain have a Gaussian pair law. The difference has variance
  $ sum_i b_i ((t_i+a)-(t'_i+a))^2=sum_i b_i (t_i-t'_i)^2. $
  Thus the two-column degree of the lifts is constant for all large $a$, including when one original flag is zero. Using $x,y$ on one ray gives the last condition of #xr("sec-scalar-hyp") with the desired centered Gaussian marginals. The other conditions are #xr("signed-limit"). Apply #xr("scalar-realization"). Applying the same difference computation to all positive dilates of two flags on a chain gives the full pair law by #xr("scalar-gaussian").

  The chain with real decreasing times is a convex cone for the entropy metric. Its image is isometric by the pairing calculation, hence preserves the midpoint and positive dilation. This proves the first identity. For the second use common time translation invariance of $j$ in the two-column formula of #xr("pair-J").
]

#rem([What happened to the original positive rank?])[
  Restriction of the new realization to positive labels uses the *limiting* degrees. A comparison with the initial rank is given by $j(s)<=J(s)$ and $g_p (s)<=f_p (s)$ there. Equality on all positive presentations holds exactly when the original degrees are already invariant under common positive time translations on each block. Indeed the limits have this invariance, and the converse follows by using the constant values. In particular a second application of the construction leaves the limiting degrees unchanged.
]
== Preservation of independence <sec-signed-product>

The pair computation leaves open the behavior of systems with several equations. A common large translation can make all the individual cuts close to a single cut of the full observation. It is important to take the limit of the *degrees* and recover the ranks afterwards.

#thm([Signed product theorem],key:"signed-product")[
  The signed rank satisfies the independent rank law of #xr("independent-rank") on arbitrary disjoint blocks. For flags supported on those blocks,
  $ F_(x ⊕ y)=F_x joinP F_y. $
  Thus $j$ and the family $g_p$ form an arithmetic rank for signed flags on the universal sample.
]

#proof[
  Take disjoint nonempty blocks $I,I'$ and let $T,T'$ be the linear filtrations of the full observations in the original positive model. Both are centered and atomless because their variances are the strictly positive entropies of the two blocks. We have to compare questions generated by labels on just one side with questions generated by labels on the other. Work on their product. For an arbitrary list of labels, each from one side, write the $i$th label as $x_i ⊕ y_i$ with one component zero.

  For a positive integer $n$ sufficiently large put
  $ X_i=F_(x_i+n 1_I), quad Y_i=F_(y_i+n 1_(I')) $
  in the original model. Then $X_i star Y_i$ is the original filtration for the lift of the product label by $n$, by independence and #xr("forced-sum"). Incorporate the offsets on one side when computing degrees. In the notation of #xr("grade-two"), increasing the two lift times by the same $s>=0$ gives precisely the diagonal family in that comparison. Therefore for any two subdivisions the graded degree is between $j$ and $J_n$ on this presentation.

  Choose the first subdivision so that $n Gr_C T$ is within $1 slash n$ of a scalar on each layer, with the scalars of total mean zero. Here the distance is on the direct sum of all layers, as in #xr("grading-limit"). Choose the second subdivision in the same way for $T'$. These choices depend just on $n$ and the blocks. On each factor grade the lifted input filtrations and subtract the assigned scalar on each layer. The matrix degree on the product is unchanged, because on each pair of layers the *same* sum of two scalars has been subtracted from every input and the total mean subtracted is zero.

  On either factor the filtration now assigned to label zero has distance at most $1 slash n$ from the zero filtration. Replace it by zero exactly. This changes the product degree by at most $2 slash n$ per column by #xr("convolution") and the image estimate in #xr("sec-common-summand"). Thus we have models on the two graded factors in which
  + each label from a single block is represented on that factor alone,
  + linear questions from the two factors have independent ranks by #xr("grade-independent"),
  + all anchored degrees of lists of the stated kind converge to $j$.

  For a fixed $n$ one may assign the zero filtration to labels not yet made positive by the lift. Every finite list eventually uses only the displayed construction. All nonzero labels in the limiting model have positive variance and hence atomless law. Apply #xr("recover-limit") to the combined list of labels. In particular the two ranks and the rank of the array defined by their row and column conditions converge. The product identity passes to the limit. If a block is empty enlarge it by a fresh coordinate and use invariance under block extension.

  Finally the independent context law identifies the two-column degree of $x ⊕ y,x$ with that of $y,0$ for every offset. Thus
  $ d(F_(x ⊕ y),F_x)^2=e(y) $
  by #xr("pair-J"). Together with the chain computation and independence, this is precisely the calibration of #xr("calibration"). The midpoint proof of #xr("forced-sum") proves the asserted addition identity. All arithmetic conditions are now given by #xr("signed-limit").
]

#source[The common lift limit is the property #raw("M64361.v892800") of project 11. Its passage to independent linear questions uses #raw("M93578.v216107") and #raw("M06140.w903551"). The outputs, including the two identities for lifts and the independent sum, are collected in #raw("M64361.w722610") and constructed in #raw("M42833.w457598").]

#ex([An opposite])[
  The flag with all times $-1$ has the same norm as the full observation. Their realized midpoint is zero by the common-chain calculation. More generally the two directions of uniform time translation give a complete line. Translating the time of a flag by $c$ on $I$ moves its image a distance $abs(c)sqrt(H(1_I))$. A scalar translation of its linear weights would change their mean, whereas the signed image always has mean zero.
]

#problems[
#exercise([A fixed positive level])[
  Check directly that extending a signed flag from $I$ to $I union I'$ by zero and lifting by $a$ gives the product of the lifted original flag with the flag of constant time $a$ on $I'$. Do the check also at the level $a$ itself.
]

#exercise([A line through a cone])[
  For flags on one block prove that the pullback of the realized metric to the family of all translates $x+c 1_I$ is the product of a Euclidean line and the metric on flags with $sum_i b_i t_i=0$. Use the constant distance of parallel translates and the CAT(0) quadrilateral inequality. Compare the distances for two flags with those obtained by replacing either or both by zero before translating. You may assume $H(1_I)>0$.
]

#exercise([Two stages])[
  Let $I_1,I_2,I_3$ be pairwise disjoint. Deduce the full three-factor independent rank law for arrays, including when the question on the first two blocks uses labels involving both. Explain why pairwise independence of the generating cuts alone would not prove it.
]
]
