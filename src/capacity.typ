#import "style.typ": *

= An adelic entropy inequality <ch-capacity>

#intro[The determinant formula explains how a prime can take away part of a real degree. To compare many primes at once, lift a box of possible inputs through the same matrix over the reals. Optimizing the side lengths gives a dual problem whose variables are probability laws. We will see precisely which entropy occurs, why one choice of laws suffices for every prime, and where an existence theorem is needed.]

== Real boxes and supporting vectors <sec-boxes>

For $s=(V,x,beta)$ let $j(beta)=J(V,x,beta)$ and write $m$ for the number of rows, $n$ for the number of columns. Give the $j$th real input coordinate radius $exp(u_j)$. The smallest box parallel to the axes containing the image has product of radii with logarithm
$ L_V (u)=sum_(i=1)^m log(sum_(j=1)^n abs(V_(i j)) exp(u_j)). $
Indeed in any one row we can match the signs of its entries to attain the full sum. Different rows need not attain their extrema simultaneously.

#defn([Capacity],key:"capacity")[
  The capacity of the presentation is the real number
  $ C(s)=inf_(u in RR^n, t>0) (L_V (u)+frac(j(beta-t u)-j(beta),t)). $
]

The second term removes the effect of the chosen input radii on the degree. The supporting vectors of #xr("J-convex") express this correction without choosing a derivative at a tie.

#lem([Directional derivative],key:"support-formula")[
  For every $u$ the infimum of the quotient in #xr("capacity") over $t>0$ equals
  $ j'(beta;-u)=max_(h in partial j(beta)) (-h dot u). $
]

#proof[
  The quotient increases with $t$ by convexity. Every supporting vector gives the lower bound. Take $t$ tending down to zero and supporting vectors at $beta-t u$. They lie in a fixed compact set by #xr("J-convex"). The limit along a converging subsequence supports $j$ at $beta$ by continuity. Using the supporting inequalities at the shifted points in the direction back to $beta$ gives the reverse bound.
]

Write $W_V$ for the product of the probability simplices on the nonzero entries of each row. For $w in W_V$ let $c(w)$ be the vector of column sums. Define
$ A_V (w)=sum_(i,j:w_(i j)>0) w_(i j) log frac(abs(V_(i j)),w_(i j)). $
This is the sum of the row entropies plus the mean logarithmic sizes of the entries chosen in the rows. It is continuous with the zero convention.

#prop([Duality of boxes and row laws],key:"capacity-dual")[
  Each supporting vector $h$ is $c(w)$ for some $w in W_V$. Moreover
  $ C(s)=max_(w in W_V, c(w) in partial j(beta)) A_V (w). $
  The maximizing law is unique. In particular
  $ 0<= C(s) <= L_V (0)=sum_i log(sum_j abs(V_(i j))). $
  Capacity is additive on block sums, even with labels on a shared experiment.
]

#proof[
  First let $h$ be a supporting vector. A set $D$ of columns demands mass at most $rk_QQ (V_D)$ by #xr("J-convex"), hence at most the number of adjacent rows. These are the cut inequalities for a flow from unit supplies at the rows to demands $h$ at the columns, with unbounded capacities along nonzero entries. Total demand equals $m$. The finite max-flow min-cut theorem supplies the required weights.

  For a fixed $u$, give entry $j$ in row $i$ probability proportional to $abs(V_(i j))exp(u_j)$. Subtracting the relative entropy of an arbitrary row law with respect to this one and summing over the rows gives the identity
  $ L_V (u)=max_(w in W_V) (A_V (w)+c(w) dot u). $
  The feasible set in the assertion is nonempty, compact and convex. Strict concavity of $-t log t$ on $[0,1]$ gives a unique maximizer. Write its value as $a$. For every $u$, using this law and its supporting vector gives $L_V (u)+j'(beta;-u)>=a$.

  For the other inequality consider the closed convex set
  $ B=\{(c(w)-h,b): w in W_V, h in partial j(beta), b<=A_V (w)\}. $
  It is the sum of a compact set and the downward vertical ray, and is convex by concavity. It contains $(0,a)$ and misses $(0,a+eps)$ for every $eps>0$. Strictly separate this last point from $B$. The last coefficient of the separating functional is nonnegative by unboundedness downwards, and cannot be zero since $(0,a)$ belongs to $B$. Normalize it to one. For some $u$ we get
  $ sup_(w,h) (A_V (w)+(c(w)-h) dot u)<a+eps. $
  The expression on the left is exactly $L_V (u)+j'(beta;-u)$ by #xr("support-formula"). Let $eps$ decrease to zero.

  The lower bound follows since all nonzero entries have absolute value at least one. The upper bound uses $u=0$. Both the row laws and the supporting vectors split as products on a block sum, so the maxima add.
]

#ex([The binary case])[
  For one row $(1,1)$ with labels $x,y$ and offsets $0,t$, let $D=X-Y$ under the pair law. By #xr("pair-J") the possible supporting weights on the second column form the interval
  $ [Prob(D<t),Prob(D<=t)]. $
  The capacity is the largest binary entropy on this interval. When $D$ is nondegenerate Gaussian, it is the entropy of the answer to the question $D<=t$. For identical labels and $t!=0$ the capacity vanishes. At the tie it is $log 2$.
]

#source[In project 11, #raw("M64137.lean"), lines 127–149, #raw("w492976") specifies the weights and their column sums, #raw("w082968") is $A_V$, and #raw("w049128") requires a supporting vector. The box formula gives an equivalent bound intrinsic to the real matrix and its filtered degree.]

== The global condition <sec-arithmetic-rank>

#defn([Arithmetic rank],key:"arith-rank")[
  An arithmetic rank is a calibrated rank over $QQ$ supplied with local degrees $f_p$ at all primes such that for every anchored presentation
  $ sum_p (J(s)-f_p (s)) log p <= C(s). $ <star>
  The sum is the supremum over finite sets of primes. Its terms are nonnegative. We call the inequality the adelic entropy bound.
]

This is an additional condition. Its strength comes from the simultaneous use of all primes, every integer matrix and every experiment. For fixed $s$, #xr("capacity-dual") allows one to use a single law of rows over the whole sum. Conversely, if for each finite set of primes and each positive error there is a feasible law bounding the corresponding sum up to that error, then the bound holds with the maximizing law. We use the same notation for the degree functions of such a rank.

#prop([Determinants and entropy],key:"star-single")[
  Every choice of local degrees satisfies the adelic entropy bound on presentations carrying a single common label.
]

#proof[
  Write $b_B=sum_(j in B) beta_j$ and $n_B=abs(det V_B)$ for a nonsingular basis. By #xr("local-single"), $J=max_B b_B$. Choose a maximizing $B$. Its indicator $bold(1)_B$ supports $j$, and
  $ 0<= J-f_p <= v_p (n_B). $
  Thus the left hand side is at most $log n_B$. This same integer occurs as the length data of the determinantal subscheme $Spec(ZZ slash n_B ZZ)$ and as the universal cost of the uniform law on $n_B$ letters in #xr("ch-rules").

  For bijections $sigma$ from the rows to $B$ put
  $ c_sigma=product_i abs(V_(i,sigma(i))), quad Z=sum_sigma c_sigma >= n_B. $
  The inequality is the triangle inequality in the determinant expansion. Draw $sigma$ with probability $c_sigma slash Z$ and set $w_(i j)=Prob(sigma(i)=j)$. These marginals have the required support, row sums one and column sums $bold(1)_B$. By the entropy formula and subadditivity,
  $ log Z &= sum_(i,j:w_(i j)>0) w_(i j) log abs(V_(i j))+H(sigma), \
    H(sigma) &<= sum_i H(sigma(i)). $
  Hence $log n_B<=A_V (w)<=C(s)$.
]

#ex([Equality and slack])[
  With a common zero label, the row $(1,12)$ and offsets $(0,3)$ give losses $2$ at two and $1$ at three. The unique supporting vector selects the last column, so both sides equal $log 12$. For the matrix of #xr("sec-determinant") with columns $(1,1),(1,-1),(0,1)$ and offsets $0,0,-c$, $c>=1$, the loss is $log 2$. The first two columns are selected. The maximizing law puts equal weight on them in each row, giving $2 log 2$. The two row choices of a random permutation determine each other. Their separate entropies count this information twice.
]

The following consequence will be decisive. Write $xi s$ for the presentation with the same matrix, every flag multiplied by $xi>0$ and every offset multiplied by $xi$. Then
$ 0 <= J(xi s)-f_p (xi s) <= L_V (0) slash log p. $
In particular the real degree is recovered at any one prime by
$ J(s)=lim_(xi arrow.r infinity) f_p (xi s) slash xi. $
This controls the leading term. Later we will retain bounded terms in the same limit to measure integral indices.

#source[The finite-set formulation with error is #raw("w988133.star") in #raw("M64137.lean"). The simultaneous entropy bound is equivalent by the compact maximum in #xr("capacity-dual").]
== A criterion without chosen local degrees <sec-order-unit>

There are two potential difficulties in #xr("arith-rank"). Individual primes could force a loss, and the choices minimizing it for different presentations could be incompatible. We now separate the two issues.

Take a small skeleton of finite experiments. At a fixed $p$ form the real vector space generated by a unit $bold(1)$ and symbols $[s]_p$ for the anchored presentations. Impose the equalities in #xr("local-laws") as linear relations, writing real constants as multiples of $bold(1)$. Order the result by the cone generated by $bold(1)$, the differences in the directions of domination and extensions, and
$ J(s) bold(1)-[s]_p. $
Thus $a<=b$ means $b-a$ is a finite nonnegative linear combination of the generators. A preorder is enough. Call the local test inconsistent if $-bold(1)>=0$. Otherwise define
$ U_p (s)=inf\{a in RR:[s]_p <= a bold(1)\}, quad
  D_p (s)=J(s)-U_p (s). $
A certificate forcing positive loss consists of a finite combination giving an upper bound strictly below $J(s)$.

#lem([Sharpness of the local test],key:"local-test")[
  Inconsistency is equivalent to nonexistence of a local degree. In the consistent case the local degrees form a nonempty compact convex set in the product topology, and
  $ D_p (s)=min_f (J(s)-f(s)). $
]

#proof[
  The positive linear functionals taking $bold(1)$ to one are exactly the local degrees by construction, so inconsistency excludes them. In the other case put $P(z)=inf\{a:z<=a bold(1)\}$. Each generator lies between scalar multiples of $bold(1)$ by the standard columns and the bound by $J$. Thus every vector has upper and lower scalar bounds. Consistency implies $P$ is finite and $P(a bold(1))=a$.

  This functional is sublinear. For any fixed $z$, there exists a linear functional $l<=P$ with $l(z)=P(z)$. Prescribe it first on the line through $z$, using $P(z)+P(-z)>=0$, and apply the real Hahn–Banach theorem. Such a functional is positive since $P(-b)<=0$ for $b>=0$. Applying the bound to both signs of $bold(1)$ gives $l(bold(1))=1$. Taking $z=[s]_p$ proves attainment. Finally the defining rules are closed affine constraints in the product of the compact intervals $[b_0 (s),J(s)]$.
]

#thm([Simultaneous realization],key:"simultaneous")[
  A calibrated rational rank admits arithmetic degrees if and only if every local test is consistent and for each presentation separately
  $ sum_p D_p (s) log p <= C(s). $
]

#proof[
  Necessity follows by minimizing. Conversely take the compact convex product of the sets of local degrees over the primes. For each $s$ and finite prime set $P$ impose the closed affine constraint
  $ B_(s,P) (f)=sum_(p in P) (J(s)-f_p (s))log p-C(s)<=0. $
  If all constraints together are impossible, finitely many already conflict. Replace their prime sets by the finite union $P$, which only strengthens each constraint. Map the compact product to the vector of these finitely many left sides for $s_1,dots,s_k$. Its image is compact convex and disjoint from the nonpositive orthant. Strict separation gives nonnegative coefficients $a_i$ with
  $ inf_f sum_i a_i B_(s_i,P) (f)>0. $
  The gap and boundedness of the image let us perturb to nonnegative rationals, then clear denominators.

  Pull all the presentations onto a common experiment, for instance their product. Form the block sum $s$ of $a_i$ copies of the respective $s_i$. Every term, capacity included, is additive. We have obtained $inf_f B_(s,P) (f)>0$. For this *single* presentation the primes can be minimized separately. By #xr("local-test") this contradicts the displayed hypothesis. Nonnegativity permits passage to the full sum.
]

The point of the quantifiers is that a certificate for each matrix may use choices peculiar to it. A direct sum of matrices detects any finite incompatibility. In this way the ordered theory reduces a simultaneous existence question to a family of numerical tests.

== Limits of arithmetic ranks <sec-arith-compact>

#thm([Transport and repetition],key:"arith-transport")[
  The arithmetic ranks with Gaussian laws on chains form a compact space in the topology of their numerical ranks and local degrees. An arithmetic rank with these laws on fair bits extends uniquely to arbitrary finite probability laws of full support. Given any arithmetic rank, the stabilization of #xr("harmonic-stabilize") can be made arithmetic, with the same repetition symmetry on each $f_p$.
]

#proof[
  For fixed $s$ all local values are bounded in a common compact interval by its standard columns and the uniform bound on the first moments of its inputs from their fixed energies. Use #xr("rank-compactness") and take products of the intervals. For any convergent net the degrees $J$ converge by #xr("J-recovers") and the integral argument following it. Local equalities and inequalities are closed. To pass the adelic bound to the limit, fix $s$ and take a convergent subnet of the maximizing row laws. The column sums of the limit support the limiting degree, since for each offset vector the supporting inequality passes to the limit. The entropy objective is continuous. The same limit law works for every finite set of primes.

  For the extension of the experiment site use the approximations in #xr("extend-experiments"). By #xr("label-control") and #xr("nearby-samples") each local degree converges independently of choices. The same proof gives uniqueness. All data in a presentation comparison can be approximated together, using product approximations where independence is required. The preceding compactness argument gives the bound in the extension.

  Finally transform every degree by applying the same repetition to all its labels, leaving offsets fixed. The linear laws, the valuation law and the comparison are inherited, including the independent context law by regrouping the copies. The adelic bound holds because the real degree of the transformed rank at *every* offset is the corresponding transformed degree. Take a converging subnet as in #xr("harmonic-stabilize"), now including all the local values. Even without initial Gaussianity, the degrees converge. In fact outside a bounded range of thresholds the absolute integrals are uniformly small by the second moment bounds, and inside use the decreasing integrands and finite grids. This proves the adelic bound by the same argument with supporting vectors. The aligned copies in #xr("harmonic-stabilize") give distances tending to zero for every input. Lemma #num("label-control") now proves the repetition symmetry for the local values.
]

#problems[

#exercise([A prescribed demand])[
  For row $(a,b)$ with $a b!=0$ and a differentiable offset point write the capacity in terms of the derivative in the second coordinate. Recover the binary formula above and determine all equality cases in $C<=L_V (0)$.
]

#exercise([A nonattained infimum])[
  Take one row $(1,1)$, identical inputs and unequal offsets. Show that the maximum in #xr("capacity-dual") is attained while no finite $u$ minimizes $L_V (u)+j'(beta;-u)$.
]

#exercise([Finite conflicts])[
  Prove that a strict violation of the numerical condition in #xr("simultaneous") can be detected using only finitely many primes and finitely many generating inequalities of their ordered spaces. Explain why the proof need not supply a bound on the size of such a certificate.
]
]
