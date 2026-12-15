#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= Recovering characteristic zero <ch-reduction>

#intro[What information about a rational subspace survives in the family of all its reductions? At a single prime, solving linear equations after reduction can create extra solutions. In the reverse direction, reducing a saturated image can produce vectors missing from the image of the reduction. For a finite linear question we can sum both discrepancies over all primes. After metric completion we can still recover the rational geometry, with a sharp distinction in the available error bounds.]

== The height of a linear operation <sec-pp-height>

Write $P_p (S)$ for the pure representative of a rational subspace $S$ and abbreviate $modp_p (S)=modp_p (P_p (S))$. Thus on a rational subspace reduction includes the passage to its pure representative. On an integral profile the same symbol just takes the band of width one. For an integral matrix $H$ put
$ I_p (H,S)=iota(H P_p (S)), quad
   I(H,S)=sum_p I_p (H,S)log p. $
This notation uses a matrix and a single subspace. For a filtration of input cuts the finer index of #xr("sec-chain-index") records several such losses in succession.

#thm([Summable height for finite questions],key:"finite-height")[
  Let $S=A(D sect kerop N)$ be a finite linear question over $QQ$ in the form of #xr("normal-form"). Clear denominators so that $A,N$ have integer entries. For every integral matrix $H$ on the output,
  $ I(H,S)<=b(mat(H A;N)), $
  where $b$ is the sum of the logarithmic row bounds of #xr("sec-image-height").
]

#proof[
  Fix $p$ and omit the subscript on $P_p$. Put $K=P(D) sect kerop N=P(D sect kerop N)$. Then
  $ H A K subset.eq H P(S) subset.eq P(H S), $
  and the saturation of the first term is the last by #xr("comparison-cuts"). Consequently $I_p (H,S)<=iota(H A K)$.

  Let $T$ be the integral image of $P(D)$ by the joint matrix with rows $H A$ and $N$. Intersect $T$ and $sat(T)$ with the coordinate subspace given by zero in the second group of rows, inside the unit lattice. The two intersections, with their trailing zero coordinates omitted, are $H A K$ and $sat(H A K)$ respectively. The first identity is integral elimination with a witness. The second follows by doing the elimination over $QQ$ and applying #xr("comparison-cuts") to the joint image and the intersection with the coordinate kernel.

  Restricting both subobjects by a common intersection contracts directed length. It follows that $iota(H A K)<=iota(T)$. Sum over $p$ and use #xr("box-height") on the joint matrix.
]

#source[For the local index, its real-valued sum and the assertion that the extended nonnegative sum is finite on finite questions, see project 11, #raw("M32461.w884184"), #raw("M32461.v918804") and the field #raw("summable") in #raw("M33392.v622112"). The bound above uses just one block matrix for a chosen presentation.]

== Two ways to reduce a question <sec-naive-red>

For an integer presentation $S=A(D sect kerop N)$ consider the two subspaces of the residue geometry
$ modp_p (S), quad S(p)=overline(A)(modp_p (D) sect kerop overline(N)). $
An overline on a matrix denotes entrywise reduction. We use $rho_p$ for the distance in the residue rank, with unary mass one. The first subspace depends on the rational answer. The second also depends on the displayed integral presentation. In particular, multiplying a row of equations by $p$ can affect the second.

#thm([An adelic bound for changing the order of operations],key:"reduction-error")[
  With the preceding notation,
  $ sum_p rho_p (S(p),modp_p (S))log p
      <= b(mat(A;N))+b(N). $
  This bound also applies to the absolute difference between the rank of $S(p)$ and the rational rank of $S$.
]

#proof[
  Again fix the prime and put $K=P_p (D) sect kerop N$. The subspace $overline(A) modp_p K$ is contained in both answers, where $modp_p$ is reduction of an integral profile. By #xr("defect-pullback") the naive kernel exceeds $modp_p K$ in rank by $iota_1 (N P_p (D))$. Taking its image by $overline(A)$ cannot enlarge that discrepancy. In the other direction $modp_p (S)$ is the reduction of $sat(A K)$, and its excess over $overline(A) modp_p K$ is $iota_1 (A K)$.

  Add these bounds. Dominate the first by the total index and the second by the total index for the joint matrix, as in #xr("finite-height"). Apply #xr("box-height") twice. The last claim uses exact preservation of rank by $modp_p$ and the Lipschitz bound for rank.
]

#cor([Forgetting the presentation],key:"model-independent")[
  If two finite presentations have the same rational answer in the rank lattice, their residue answers have distances summable with weights $log p$. If their rational answers differ by distance $d$, the distances of their residue answers tend to $d$ as $p$ tends to infinity.
]

#proof[
  For equal answers use the triangle inequality through the common reduction. In general form the sum and the intersection of the presentations by a joint system with witnesses. Their evaluations over the residue field are the sum and intersection of the respective evaluations. Apply #xr("reduction-error") to the ranks of these two expressions and subtract. In fact the resulting errors in distance are again absolutely summable with weights $log p$.
]

For example this is stronger than a bound of order $1 slash log p$ for a fixed finite system. The error times $log p$ tends to zero. In finite-dimensional linear algebra one often excludes finitely many primes by nonzero minors. Here arbitrary small positive real ranks are possible, so the estimate on a sum is the useful statement.

== A reduced product of the residue lattices <sec-residue-product>

For each arity $m$ take sequences $S_p$ of residue subspaces in $m$ coordinates. Identify two sequences when $rho_p (S_p,T_p)$ tends to zero. Their quotient carries the metric
$ rho_infinity ((S_p),(T_p))=limsup_(p arrow.r infinity) rho_p (S_p,T_p). $
It is finite, since the rank of the ambient space is $m$. Integral matrix operations, intersections and direct sums are well defined on the quotient by the contraction properties. Rational matrices act by reducing coefficients at every prime avoiding the finitely many denominators. Choices at the excluded primes have no effect. We refer to this construction as the reduced product. No choice of ultrafilter is required.

#thm([Faithful recovery of the rational lattice],key:"residue-recovery")[
  The map $S |-> (modp_p (S))_p$ induces an isometric embedding of the completed rational rank lattice in this reduced product. It preserves sums, intersections, direct sums, rational matrix images and inverse images. For any two elements the distance on their images is an actual limit,
  $ lim_(p arrow.r infinity) rho_p (modp_p (S),modp_p (T))=rho_QQ (S,T). $
  The assertions also hold on the completed union of finite sample blocks in #xr("sec-complete-descent").
]

#proof[
  For finite questions the limit follows from #xr("model-independent") and #xr("reduction-error"). Every finite operation applied to finite questions can be presented by combining their systems of equations. Except at the primes dividing the denominators used in the combination, evaluating this system gives exactly the corresponding operation on the residue answers. By #xr("reduction-error") we may replace each answer by the reduction of the rational subspace.

  Now approximate $S,T$ by finite questions. The reductions of the approximations are uniformly close to those of $S,T$ at *all* primes by #xr("defect-distance"). The triangle inequality proves convergence of distances and preservation of the limit. The same uniform continuity applies to every stated operation, giving the identities on the quotient. Refinements preserve the entire comparison by #xr("comparison-cuts"). We may therefore take the directed union first and apply exactly the same approximation argument.
]

In particular, if an inclusion between two completed rational subspaces fails, its directed difference is bounded away from zero at every sufficiently large prime. This follows from the distance formula together with the exact ranks of the two reductions. The theorem does not claim that an arbitrary sequence of residue subspaces comes from a rational one.

== The effect of completion <sec-completion-counter>

The summability assertion for a fixed finite expression has a genuine boundary. We give an example in the completed union. Assume the arithmetic rank has a flag with nondegenerate Gaussian weight law, as supplied by #xr("arith-transport") after stabilization of any arithmetic rank on nontrivial samples.

#prop([Arbitrarily slow convergence],key:"slow-reduction")[
  Given any function $e(p)>0$ on the primes tending to zero, there is a subspace $S$ in two coordinates in the completed union and a single coordinate projection $H$ for which
  $ r_QQ (H S)-r_p (overline(H) modp_p (S))>e(p) $
  at infinitely many primes. We can also arrange that $I(H,S)=infinity$.
]

#proof[
  Take copies of the flag on disjoint independent sample blocks. On block $i>=1$ choose a cut $U_i$ of rank $a_i=2^(-i-2)$ using continuity and strict increase of the Gaussian distribution function. Choose distinct increasing primes $p_i$ so large that $e(p_i)<a_i slash 2$ and $a_i log p_i>=1$. Set
  $ S=⋁_(i>=1) binom(1,p_i) U_i, quad H=mat(0,1), quad
      T_i=⋁_(j!=i) U_j. $
  These joins are limits of finite sums by #xr("lattice-complete"). We have $H S=T_i+U_i$. By independence on the disjoint blocks and passage to the limit,
  $ r_QQ (H S)-r_QQ (T_i)=a_i (1-r_QQ (T_i))>=3a_i slash 4, $
  since $sum_i a_i=1 slash 4$.

  The rational row $(-p_i,1)$ takes $S$ into $T_i$. Indeed it kills the $i$th generator and takes each other one into its corresponding $U_j$. Applying #xr("comparison-cuts") and #xr("specialization") gives at $p_i$
  $ overline(H) modp_(p_i) (S) subset.eq modp_(p_i) (T_i). $
  This proves the required lower bound on the loss of rank. Each such loss is at most the corresponding total index $I_(p_i) (H,S)$ by #xr("specialization"). Their weighted sum diverges by our choice of primes.
]

In this example the ranks of the reductions of $S$ itself are still exact. It is the interaction with one *projection* that has lost the summability property. The distinction between finite questions and their completion will be important in defining degrees for arithmetic subspaces.

#problems[
#exercise([A quantitative inclusion test])[
  For integer presentations of $S,T$ produce an explicit $C$ such that the sum over the primes of $log p$ times the absolute error in the directed difference of their naive residue answers is at most $C$.
]

#exercise([A stronger equivalence relation])[
  On sequences of residue subspaces impose the relation $sum_p rho_p (S_p,T_p) log p<infinity$. Show that it is compatible with all the finite linear operations, and identify the sublattice of rational questions for which the proof of #xr("residue-recovery") applies to this relation.
]

#exercise([Countable samples])[
  In #xr("slow-reduction") justify the independence identity with the infinite join by computing it first with finitely many blocks. Can the sequence of exceptional primes be restricted to an arbitrary prescribed infinite set?
]
]
