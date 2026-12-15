#import "style.typ": *

= Linear questions and real rank <ch-rank>

#intro[We will ask linear questions about a finite collection of observations. The answers must include the rank of every system one can form by introducing and then eliminating auxiliary variables. This formulation permits a geometric construction from scalar data. It places no bound on the ordinary dimension of the space that eventually realizes the answers.]

== The language of linear systems <sec-pp>

Fix a field $K$ and an experiment $A$. Introduce a vector space symbol $W$. For each positive flag $x$ of #xr("flag-energy") introduce symbols
$ U(x,a) subset.eq W quad (a in RR). $
For fixed $x$ the spaces decrease as $a$ increases. The zero flag has $U(0,a)=W$ for $a<=0$ and $U(0,a)=0$ for $a>0$. The variable $a$ is a new filtration parameter. Even for an observation supported at positive heights it may range over the entire real line.

#defn([Linear question],key:"pp")[
  In $W^n$ allow solution sets of finitely many homogeneous $K$-linear equations and requirements $v in U(x,a)$, followed by projection away from any auxiliary variables. Here $v$ may be a linear combination of the variables. Two descriptions are identified if they give the same subspace in every interpretation by a $K$-vector space with the prescribed decreasing families. Such descriptions are called *positive primitive formulas*. Denote the resulting ordered set by $L_n (A)$ with order given by universal inclusion.
]

Finite sums and intersections of these spaces belong to the language. So do direct sums in larger arities, images by scalar matrices, and inverse images. Each follows by keeping the equations of all inputs and imposing the relation defining the operation. A refinement pulls back the flag labels, so it acts on such formulas. It takes any valid inclusion to a valid inclusion.

#lem([One box and two matrices],key:"normal-form")[
  Every linear question has a presentation
  $ S=M(D sect kerop N), quad D=⨁_j U(x_j,a_j), $
  where $M,N$ are scalar matrices with the same column indices. Every such presentation is a linear question.
]

#proof[
  Introduce a new variable for each combination constrained to lie in a specified step and include its defining equation. Use $U(0,0)$ on unrestricted variables. The equations give $N$ and the output gives $M$. Conversely retain the inputs in $D$ as existential variables.
]

#ex([A common part])[
  Put $D=U(x,a) ⊕ U(y,b)$, $N=(1,-1)$ and $M=(1,0)$. The presentation gives $U(x,a) sect U(y,b)$. Dropping $N$ and taking $M=(1,1)$ gives their sum. No joint spectrum is being assumed at this stage.
]

#prop([A finite test for inclusion],key:"finite-pp")[
  To test $S subset.eq T$ universally, it suffices to test the membership of a single tuple in a finite-dimensional interpretation constructed from the displayed presentation of $S$.
]

#proof[
  Let the columns for $S$ be indexed by $J$. Begin with a free space on letters $e_j$, $j in J$. Quotient by the span of the rows of $N$, regarded as combinations of these letters, and kill also those $e_j$ forced to be zero by a zero-flag step. Call the quotient $V$. For $x!=0$ interpret $U(x,a)$ by the span of the images of letters with $x_j=x$ and $a_j>=a$. Use the prescribed spaces at the zero flag. Then the tuple $e$ of images is a witness to $M e in S(V)$.

  Any witness $w$ for membership in $S$ in another interpretation defines a map $V arrow.r W$ taking $e_j$ to $w_j$. It carries each step into the corresponding step, so it preserves every linear question, including the auxiliary witnesses. Hence if $M e in T(V)$, all outputs of $S$ lie in $T$. The converse follows by testing in $V$ itself.
]

For rational matrices, with order comparisons for the real labels supplied, this test uses only Gaussian elimination. It is important that we make the test before introducing rank. The rank can impose extra identifications depending on arithmetic data.

== A numerical description <sec-rank>

#defn([Rank],key:"rank-axioms")[
  A rank assigns real numbers $r_A (S)>=0$ to the linear questions in all arities and on all experiments. It is unchanged by refinement and monotone under inclusion. It satisfies
  $ r(0)=0, quad r(W)=1, quad r(S ⊕ T)=r(S)+r(T), $
  $ r(S)=r(S sect kerop M)+r(M S) $
  for every scalar matrix $M$ of appropriate size. We suppress $A$ when all questions have been pulled back to the current experiment.
]

Thus $0<=r(S)<=n$ in arity $n$. The final axiom is rank-nullity. Taking any family of finite-dimensional interpretations and dividing ordinary dimension by the dimension of $W$ gives such ranks when the normalized ranks are compatible with changes of sample. We will require far more of the steps than these axioms alone give.

#thm([Elimination in rank],key:"eliminate")[
  Write $R(M,D)=r(M D)$ for an image of a box as in #xr("normal-form"). Then
  $ r(M(D sect kerop N))=R(mat(M;N),D)-R(N,D). $
  In particular the image ranks determine the entire rank. Over $QQ$ it suffices to know them for integer matrices.
]

#proof[
  Project the joint image to its second set of rows. Its kernel is the indicated output embedded with zero second component. Coordinate insertion is injective and hence preserves rank. For rational matrices clear denominators, since multiplication of the output by a nonzero scalar is invertible.
]

For the intersection in the preceding example this gives the familiar modular identity
$ r(S+T)+r(S sect T)=r(S)+r(T). $
Indeed for arbitrary $S,T$ the kernel of addition on $S ⊕ T$ is the graph of negation over $S sect T$. All identifications are made by scalar matrices.

#defn([Directed difference],key:"directed")[
  For questions of the same arity put
  $ delta(S,T)=r(S)-r(S sect T), quad
    rho(S,T)=delta(S,T)+delta(T,S). $
  Thus $delta(S,T)=r(S+T)-r(T)$.
]

#lem([Calculus of the difference],key:"rank-calculus")[
  The directed difference satisfies
  $ delta(M S,T)&=delta(S,M^(-1) T), \
    delta(S,U)&<=delta(S,T)+delta(T,U). $
  Intersection or sum with a fixed subspace, image and inverse image by a fixed matrix are nonexpanding for $delta$, and hence for the pseudometric $rho$.
]

#proof[
  Apply rank-nullity to $S$ and $S sect M^(-1)T$, whose kernels agree. This proves the first identity. If $S' subset.eq S$ then $delta(S',U)<=delta(S,U)$ by the formula using sums. In particular
  $ r(S sect T)-r(S sect T sect U)<=delta(T,U), $
  which gives the directed triangle inequality. The same monotonicity proves the assertion for intersection. For sum, compare $r(S+T+U)-r(T+U)$ with $r(S+T)-r(T)$ by modularity. For image use the first identity with $T$ replaced by $M T$, and for inverse image use it with $S$ replaced by $M^(-1)S$.
]

The data in #xr("rank-axioms") and the relative dimension are interchangeable. For the reverse direction, suppose a relative dimension vanishes under inclusion, is unchanged when the second argument is intersected with the first, adds on nested triples and satisfies the image identity of #xr("rank-calculus"). Normalize $delta(W,0)=1$. Taking $r(S)=delta(S,0)$ recovers the formula for $delta$ by nested additivity and gives rank-nullity by the image identity. Direct-sum additivity follows from projection onto one factor and the kernel identification by coordinate insertion.

#source[Compare project 11, #raw("M52415.lean"), lines 13–31 and 80–86, for the distinguished subspaces and their finite generation by operations. In #raw("M03434.lean"), lines 13–32, relative dimension initially takes values in the extended nonnegative reals. Finite mass bounds the ranks in every finite arity by rank-nullity on coordinate projections. Our notation uses the resulting finite real values.]

== Completion <sec-lattice-completion>

Identify questions of distance zero and complete each metric space. Denote the result by $cal(L)_n (A)$. Since rank is Lipschitz, it extends uniquely. All the operations above also extend, using the sum metric on a product of finitely many inputs. Identities of finite operations pass to the completion by continuity. An inclusion between expressions in these operations can itself be written as an identity using intersection.

#thm([The completed lattice],key:"lattice-complete")[
  Each $cal(L)_n (A)$ is a complete modular lattice with strictly increasing rank and the given complete metric. Increasing and decreasing sequences converge to their supremum and infimum. Every refinement acts isometrically and preserves all joins and meets.
]

#proof[
  The lattice identities and modular rank identity pass to the completion. The order is $S<=T$ if and only if $delta(S,T)=0$. Indeed this condition gives $rho(S,S sect T)=0$. It is therefore a closed order, and for comparable elements the distance equals the absolute rank difference. The modular law for the lattice follows from the modular rank identity and strictness, or by continuity of the equivalent lattice identity.

  An increasing sequence is Cauchy since the distances telescope in the bounded ranks. Its limit is a least upper bound by closedness of order. Given an arbitrary family take finite joins whose ranks approach the supremum of the ranks of all finite joins. Take cumulative joins and their increasing limit $T$. Adjoining any member of the family does not increase the limit rank by continuity. By strictness it is already below $T$. Thus $T$ is the join. Reverse this argument for meets.

  Refinements act by isometries since ranks and finite operations are preserved. Their extensions preserve the countable approximations above and the ranks of all finite joins and meets. This proves the final assertion.
]

#cor([Continuity of intersections])[
  If $S_i$ is an increasing family indexed by a directed set with join $S$, then $T sect S$ is the join of the $T sect S_i$. The dual assertion holds for sums and decreasing families.
]
#proof[
  The countable construction in #xr("lattice-complete") can use members of the directed family itself by enlarging at each step. Intersect its limiting sequence with $T$ and apply #xr("rank-calculus").
]

#problems[

#exercise([Discreteness at the point])[
  At the one-point experiment all flags are zero. Show that $cal(L)_n (*)$ is the ordinary lattice of subspaces of $K^n$, with its usual integral rank.
]

#exercise([A submodular function])[
  For a finite collection $S_i subset.eq W^n$ put $r(J)=r(sum_(i in J) S_i)$. Prove that $r$ is submodular on subsets and describe the condition for equality.
]

#exercise([Completeness by nested sequences])[
  Assume only strictness of rank and existence of limits in $rho$ for every monotone sequence. Prove metric completeness by selecting a subsequence with summable successive distances and comparing the joins and meets of its tails.
]
]
