#import "style.typ": *

= Limits and repetitions of experiments <ch-stability>

#intro[We can now answer two existence questions about the axioms in the preceding chapter. Do the normal laws have to be assumed? Does starting with fair bits prevent one from measuring other probabilities? We construct an averaging operation on the experiments which resolves the first question. A separate continuity argument resolves the second. We must later check that these constructions preserve the local arithmetic bounds as well.]

== A compact space of ranks <sec-compact>

We work first with positive rational states, or with dyadic states. The labels on a given sample are the positive flags of #xr("flag-energy"), with arbitrary real heights. Give ranks the topology of pointwise convergence on all linear questions.

#thm([Compactness],key:"rank-compactness")[
  Calibrated ranks satisfying the Gaussian law on chains form a compact space. If $K$ is countable this space is metrizable. The same assertions hold after requiring Gaussianity on every pair.
]

#proof[
  Each rank of an $m$-ary question belongs to $[0,m]$. Inside the product of these compact intervals, all the conditions in #xr("rank-axioms") and #xr("independent-rank") are closed equalities or inequalities on finitely many coordinates. Next prescribe the Gaussian upper tails on all common chains, including the marginal law of each $F_x$. These again are closed equations on the ranks of questions.

  These marginal equations ensure the filtration conditions of #xr("L2-filtration") in the completion for any limit rank. For instance $U(x,a)$ is contained in every $U(x,b)$ for $b<a$ and has the same rank as their meet by continuity of the closed upper tail from the left. The end limits and second moments follow in the same way. In particular the zero-energy case has the specified jump at zero.

  For arbitrary pairs the bivariate upper tails converge pointwise under convergence of ranks, so the joint laws converge weakly. The marginal second moments are fixed, hence the pairings converge. Indeed the integral of $abs(u v)$ outside $abs(u),abs(v)<=R$ is bounded by the sum of two Cauchy–Schwarz bounds using the second moment tail of one fixed marginal and the total second moment of the other. Thus the forgetting identity in #xr("calibration") is closed. Gaussianity on all pairs is closed as well since their covariance matrices converge. These arguments work for nets, or by using finite subdivisions and the uniform tail bounds directly.

  For metrizability restrict to rational heights and rational thresholds. Within each fixed chain, covariance gives convergence in $d$ when the heights converge. Then #xr("single-cut") gives convergence of the subspaces at a fixed threshold when the limiting flag has positive energy. Thresholds may also be approximated from below, using the marginal law. Use the prescribed zero flag exactly. Every finite formula is continuous under these approximations by #xr("rank-calculus") applied recursively. For countable $K$ only countably many restricted questions occur. The resulting restriction map is a continuous injection into a countable product of intervals, hence a homeomorphism onto its image by compactness.
]

#cor([Countability of constants],key:"countable-constants")[
  For countable $K$ every rank as in #xr("rank-compactness") has a countable field of constants.
]

#proof[
  The rational approximations in the proof give separability of each completed lattice. There are countably many finite blocks, hence $cal(L)_2^infinity$ is separable. The graphs of distinct global scalars have mutual distance two, so only countably many occur.
]

== A weighted repetition <sec-weighted-repeat>

Let $c=(c_1,dots,c_s)$ have nonnegative real entries with $sum_i c_i^2=1$. On $s$ independent copies of the same experiment form
$ T_c x= ⨁_(i=1)^s c_i x. $
All flags in a question are transformed using the *same* copies. Thus a linear question over $A$ becomes a question over $A^(tensor s)$ by sending a step $U(x,a)$ to $U(T_c x,a)$. We leave the scalar equations and the thresholds unchanged.

#lem([Transforming a rank],key:"rank-transform")[
  Substituting $T_c$ into any calibrated rank gives a calibrated rank. The relative position of the transformed pair $x,y$ is the law of
  $ sum_i c_i (u_i,v_i), $
  where $(u_i,v_i)$ are independent with the original pair law. In particular *every* pairing and distance between label filtrations is unchanged.
]

#proof[
  A universal inclusion between formulas stays valid after replacing the labels, since the transformed steps decrease and the zero flag stays zero. Refinements act on all copies simultaneously. Independence is preserved by regrouping the copies of a product into the product of the two lists of copies. By #xr("forced-sum") the transformed filtration is the sum of the independent scaled filtrations, so #xr("convolution") gives the distributional assertion. Since the means are zero and $sum_i c_i^2=1$, the second moments and cross moments are unchanged. This proves calibration, including the forgetting identity.
]

We seek one limit rank that is invariant when different independent blocks are repeated by different amounts. Replacing the rank by an ordinary convex average need not preserve independence, whose equation is quadratic. Instead we use a slowly varying list of sizes. Write
$ h_N=sum_(i=1)^N frac(1,i), quad a_i^((N))=frac(1,sqrt(i h_N)) quad (1<=i<=N). $

#lem([Matching the coefficients],key:"harmonic-match")[
  For fixed $c$ as above form the list of products $a_i^((N)) c_j$, sort it in decreasing order, and pad $a^((N))$ with zeros to the same length. The Euclidean distance between the two lists tends to zero.
]

#proof[
  Omit zero multipliers. Before dividing by $sqrt(h_N)$, let $b_l$ be the $l$-th largest of $c_j slash sqrt(i)$. The number of products at least $1 slash sqrt(t)$ is
  $ sum_j min(N,floor(t c_j^2)). $
  This is at most $t$ for all $t>0$ and at least $t-s$ for $t<=N$. Hence $b_l<=1 slash sqrt(l)$, and $b_l>=1 slash sqrt(l+s)$ for $l<=N-s$. For the first $N-s$ terms the squared differences have bounded total, since
  $ (1 slash sqrt(l)-1 slash sqrt(l+s))^2 <= 1 slash l-1 slash (l+s). $
  The remaining tail is bounded in squared norm by a constant depending only on $s$, by summing $1 slash l$ up to $s N$ starting at $N-s+1$. Divide by $h_N arrow.r infinity$.
]

#defn([Stability under repetition],key:"stable-rank")[
  A rank is stable under repetition if the following does not change any linear question's rank. Present its input flags as $x_i=⨁_j x_(i j)$ over independent blocks $A_j$. Choose in each block a list $c^j$ of nonnegative coefficients of Euclidean norm one. Replace each $x_i$ by $⨁_j T_(c^j) x_(i j)$, using the same copies within a block for all the labels.
]

#thm([A stable Gaussian realization],key:"harmonic-stabilize")[
  From any calibrated rank one obtains a rank stable under repetition, with Gaussian relative positions for all pairs. All pairings between label filtrations agree with the original pairings. The construction requires only finite second moments in the initial rank.
]

#proof[
  Apply #xr("rank-transform") with $a^((N))$ and take a converging subnet in the compact product of rank intervals. The finite rank axioms and independence pass to the limit. First we verify convergence at the steps.

  For the pair law of any fixed $x,y$ write $phi$ for its characteristic function and $Sigma$ for its covariance. The characteristic function of the transformed pair at $t$ is $product_i phi(a_i^((N))t)$. Since $max_i a_i^((N)) arrow.r 0$, the expansion in #xr("normal") gives
  $ sum_i log phi(a_i^((N))t) arrow.r -frac(1,2)t^top Sigma t. $
  Here use the branch of the logarithm near one. The total remainder tends to zero since the sum of the squared coefficients is one. By the continuity theorem for characteristic functions we have weak convergence to the indicated Gaussian. Whenever both variances are positive, boundaries of the upper rectangles have limiting mass zero even for a singular covariance. For a zero variance the corresponding original flag is zero and its coordinate is identically zero for every $N$. Thus convergence holds for the closed upper tails at every threshold.

  It follows that the limit rank has the stated Gaussian laws. The verification of #xr("L2-filtration") in #xr("rank-compactness") applies. Since all the limiting covariances are the original ones, calibration holds.

  Now compare the rank of a fixed question with the rank after the replacements in #xr("stable-rank"), both computed in the $N$-th transformed model. In block $j$ the two lists of coefficients before taking the rank are $a^((N))$ and the products of that list with $c^j$. Reorder entire copies in that block and insert unused copies so that the lists are aligned as in #xr("harmonic-match"). These rearrangements are measure-preserving and shared by all columns.

  If the aligned lists in block $j$ are $b^j,d^j$, the squared distance of the two realizations of label $i$ on this common sample is
  $ sum_j norm(b^j-d^j)_2^2 e(x_(i j)). $
  Indeed the pair law of each summand has its two coordinates equal to the same weight multiplied by the corresponding two scalars. Apply #xr("convolution") and centering. This expression tends to zero by #xr("harmonic-match"). By #xr("single-cut") the rank distance at each fixed threshold tends to zero as well. Here the marginal distributions converge to a Gaussian with no atom at that threshold, or the label is the zero flag on both sides. To justify the first case, keep $h$ fixed in #xr("single-cut"), take the upper limit and then send $h$ to zero. Each finite formula has a rank difference tending to zero by repeated use of #xr("rank-calculus"). This proves stability for the limit rank.
]

#source[In project 11 the field #raw("power") of #raw("M35644.w058570") uses the equal coefficients $1 slash sqrt(q_j)$ in each independent block. See #raw("M73749.lean"), lines 250–265, for the precise repeated inputs, and lines 288–301 for weighted copies as an auxiliary construction. #xr("harmonic-stabilize") gives the stated invariance for arbitrary fixed nonnegative coefficients at the level of positive flags. The source also treats signed flags and residue coefficients. See #xr("ch-signed") for the realization with signed times.]
== From fair bits to real probabilities <sec-extension-exp>

Assume a calibrated rank with the Gaussian law on chains is given on all dyadic states. The universal sample of fair bits suffices by #xr("sec-universal-stream"). In this section $H$ means ordinary Shannon entropy, with the same logarithmic normalization. It is continuous on each closed finite simplex, since $-t log t$ extends continuously by zero at zero.

#lem([Comparing nearby samples],key:"nearby-samples")[
  Let $u,v$ be two functions from the same experiment to the same set of $m>=2$ labels, with $Prob(u!=v)=eps$. Pull a fixed flag $x$ of those labels back along $u$ and $v$. If its highest active level is $T$, then
  $ d(F_(u^* x), F_(v^* x)) <= 2 T sqrt(H_2 (eps)+eps log(m-1)), $
  where $H_2 (s)=-s log s-(1-s)log(1-s)$ with the endpoint convention.
]

#proof[
  Given $v$, specify first whether the two labels disagree, and in the affirmative case which of the remaining $m-1$ values occurs. By the chain rule and the maximal entropy of a uniform law,
  $ H(u ∣ v) <= H_2 (eps)+eps log(m-1). $
  For any fixed partition $Z$, the same bound holds for $H(Z(u) ∣ Z(v))$. Condition on the disagreement indicator of the *original* labels. When they differ there are at most $m-1$ possibilities for $Z(u)$ if $Z$ has at most $m-1$ blocks, and if it has $m$ blocks it distinguishes all the labels. The reverse bound is identical.

  For the single observation $Z$, use the triangle through the joint observation and calibration on comparable pairs. Its two side lengths are the square roots of the two conditional entropies just bounded. On the chain with coordinates $t_i$, the flag is the sum of the elementary rays $u(X_i)$ of #xr("sec-observation-flags") with coefficients $t_i-t_(i+1)$. This remains true of its image under $F$ using $joinP$ in any fixed order, since each chain cone is convex and the sum is twice the midpoint. Apply #xr("sum-Lipschitz") and sum the coefficients to obtain $T$.
]

#thm([Extension of the coefficient geometry],key:"extend-experiments")[
  There is a unique extension of the given rank to finite sets with arbitrary strictly positive real probabilities which is calibrated and has the Gaussian law on chains. It is continuous in the law for fixed partitions, heights and thresholds on such a set. Stability under repetition and Gaussianity on all pairs pass to the extension if present.
]

#proof[
  For a fixed finite set approximate its law $p$ by positive dyadic laws $p_n$. Every pair $p_n,p_l$ has a dyadic coupling in which the two labels differ with probability
  $ frac(1,2) sum_i abs(p_n (i)-p_l (i)). $
  Match the smaller of the two masses at each label, then fill the remaining rows and columns successively, always taking the smaller residual mass. Discard zero cells. The pullbacks of the two versions of each flag are close in the metric by #xr("nearby-samples"). For a nonzero flag its energies tend to a positive limit since the limiting masses are positive. Its Gaussian densities are therefore uniformly bounded along the tail of the sequence. By #xr("single-cut") the ranks of the differences of corresponding cuts tend to zero. The zero flag is constant throughout. The contraction estimates of #xr("rank-calculus") now give a Cauchy sequence for the rank of every linear question. The same argument comparing two approximations proves independence of the choices.

  The rank axioms pass to limits. For a refinement, approximate its source and take the induced laws on its target. For independent samples, use the product of approximating laws. This verifies naturality and independence with exact maps at each finite stage. Entropy increments converge, so the common-chain Gaussian laws converge at every required threshold, including the prescribed zero flag. The same verification as in #xr("rank-compactness") gives the filtration and moment conditions. For the forgetting condition take product approximations. Stability under repetition is a rank equality on such products and passes to the limit as well.

  Conversely a calibrated extension with the stated Gaussian law must be continuous by the same coupling estimate, now for real probabilities. Thus it is uniquely determined on the dense set of dyadic laws.
]

This extension retains a finite sample at every stage. For example one can take a finite collection of measurable functions of finite range on an arbitrary probability space, remove null atoms of their joint law and use precisely the corresponding coefficient geometry. There is no need for a specified presentation of the sample space as an infinite product.

#cor([Countably valued observations],key:"countable-obs")[
  Fix a probability space. The metric images of finite observations extend canonically, in a common complete cone, to countably valued random variables of finite Shannon entropy, modulo almost sure equality and relabeling. Comparable variables have squared distance equal to their entropy difference. The additivity rule for independent variables persists.
]

#proof[
  Use the completed directed union of the lattices over all finite measurable partitions of this probability space modulo null sets, ordered by refinement. All the finite constructions and #xr("fil-complete") apply there. Given a countable variable $X$, take the partition $X_n$ distinguishing the first $n$ values and grouping the others in a single remaining block, omitting it if null. Its entropy tends to $H(X)$ by the defining sum and continuity of $-t log t$ at zero. By comparability its images are Cauchy. Two such truncations from different enumerations can be compared via their joint refinement of entropy at most $H(X)$, so their limits agree.

  For $Y$ determined by $X$, use $X_n ∨ Y_n$ in place of $X_n$ in the comparison. Its entropy lies between $H(X_n)$ and $H(X)$ and it dominates $Y_n$. This gives the stated distance on passing to the limit. For independent $X,Y$ the truncations are independent and their joint entropy tends to $H(X,Y)$. Joint truncations and truncations of the pair therefore give the same limiting point, by the same comparison through a common refinement. Use #xr("sum-Lipschitz") to pass to the sum.
]

#source[Project 11, #raw("M45710.lean") and #raw("M17735.lean"), uses approximation by bits to pass from the fair-bit model to the model with all finite alphabet sizes. The argument above separates continuity of the rank from the later continuity of local arithmetic degrees. The latter has to hold uniformly for every prime.]

#problems[

#exercise([What happens on the boundary?])[
  Take a Bernoulli variable with probabilities $1-s,s$ and let $s$ decrease to zero. Compare the limits of the filtration in $d$ and of the rank of its zero cut. Explain the use of strictly positive limiting laws.
]

#exercise([Power laws])[
  For $b_i=i^(-alpha)$, $1<=i<=N$, normalize the vector to have Euclidean norm one. For which $alpha>=0$ does #xr("harmonic-match") hold even for the list $(1 slash sqrt(2),1 slash sqrt(2))$?
]

#exercise([Recognizing independence])[
  Extend the criterion of zero pairing from #xr("pair-bounds") to two countably valued observations of finite entropy. You may argue first with finite truncations and use monotonicity of mutual information under coarsening.
]
]
