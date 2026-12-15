#import "style.typ": *

= Independence and the field of constants <ch-independent>

#intro[How should subspaces attached to independent experiments interact? An array of vectors can be tested by its columns using one experiment and by its rows using another. A single multiplicativity condition on the rank of these arrays gives an exact external product. It also forces the coefficients seen after descent to form a commutative field.]

== The product on two axes <sec-independent>

For $S in cal(L)_m (A)$ and $T in cal(L)_n (B)$, pull both to the independent experiment $A tensor B$. Define
$ S star T = braces(u in W^(m times n):
    "each column is in" S, "each row is in" T). $
This uses intersections and scalar inverse images. In particular when $m=n=1$ it is the intersection after pullback to the independent experiment. The entries remain in one copy of $W$ per cell.

#defn([Independent rank],key:"independent-rank")[
  The rank is independent if for all experiments $A,B$ and their linear questions
  $ r(S star T)=r(S)r(T). $
  This requirement uses a new independent sample in each variable, even when $A=B$.
]

#prop([Independence after descent],key:"sat-indep")[
  The identity of #xr("independent-rank") holds for completed questions on separate samples. It also holds for $S in cal(D)_m (A)$, $T in cal(D)_n (B)$ in the sense of #xr("saturation").
]

#proof[
  First use continuity of the finite operations for completion on each sample. For the second assertion present $A$ and $B$ by finite disjoint coordinate blocks with sample maps $u,v$. Approximate the two subspaces in the universal completion by finite-block subspaces to within $eps$ in rank distance. We may include the block of $u$ in the first approximation and that of $v$ in the second.

  Move all coordinates outside the block of $u$ in the first approximation to fresh copies of their respective alphabets, disjoint from both original blocks and the second approximation. This change fixes $u$, hence fixes $S$, so the error is unchanged. Likewise move all extra coordinates of the second approximation to another fresh set while fixing $v$. The two approximations now belong to independent blocks. Apply the first assertion there and pass to the limit. The product of the invariant subspaces is fixed by the stabilizer of $(u,v)$, as required.
]

#thm([External tensor product],key:"external-tensor")[
  Independent ranks give a bi-exact product
  $ cal(B)(A) times cal(B)(B) arrow.r cal(B)(A tensor B) $
  and likewise for $cal(A)$. It is associative and symmetric up to the canonical isomorphisms and multiplies ranks. Its value on a pair of subquotients is
  $ (S slash S_0) star (T slash T_0) = (S star T) slash (S_0 star T+S star T_0). $
]

#proof[
  For fixed $T$, intersection in the first variable commutes with $star T$ by the column conditions. For sums there is an inclusion
  $ (S star T)+(S' star T) subset.eq (S+S') star T, $
  which is equality by #xr("sat-indep"), modularity and strictness. For a scalar matrix $M$ on the first axis there is an equality
  $ (M S) star T=(M tensor 1)(S star T). $
  In fact the right side lies in the left by the row conditions, and its kernel on $S star T$ is $(S sect kerop M) star T$. Hence the ranks agree. Inverse images commute with the product inside the ambient arrays satisfying the row conditions, as one sees directly. Each argument holds for the other variable.

  Thus applying $star T$ to the graph of a linear map and grouping the input and output arrays gives the graph of a map on the corresponding quotients. This preserves composition since the projection and intersection used to compose graphs commute with the product. Kernels and images are preserved by the same identities. This constructs an exact functor for fixed $T$. For $T_0<=T$ the resulting maps on all objects are monic, by the intersection identity
  $ (S star T_0) sect (S_0 star T)=S_0 star T_0. $
  Divide the functor for $T$ by the one for $T_0$. The quotient is exact by the kernel-cokernel sequence for the two short exact rows with injective vertical maps, and its objects are given by the displayed formula. Modular rank and #xr("sat-indep") give their ranks.

  To see that the actions of arrows on the two axes commute, take two graphs $G,H$. An element of $G star H$ has four rectangular blocks. They consist of input, the two intermediate answers and the common output, according to whether one follows a row or a column first. The projection to the input is onto $S star T$ by applying the image identity to both axes. The possible choices of intermediate answer differ by the denominator subspaces of the corresponding quotients. Hence the two composites on the quotient agree. Finally writing arrays with three axes proves associativity, since the three conditions are independent of their order and the denominator is the sum of the subspaces with one denominator axis. Permuting axes gives the symmetries and their compatibility.
]

#rem([Reusing a sample])[
  For a unary subspace of rank strictly between zero and one, intersection with itself has rank $r$, while intersection with a fresh copy has rank $r^2$. The product is external. Pulling back along a diagonal sample map would require that the diagonal preserve the independent product law, which fails for a nonconstant experiment.
]

#source[The column and row operation is #raw("v747052.Sub.w668941") in project 11, #raw("M17294.lean"), lines 15–18. Its independence law #raw("w313321") on generated subspaces is imposed for disjoint supports. #xr("sat-indep") shows why this suffices for the product used here.]

== A field reconstructed by descent <sec-constants>

#thm([Constants],key:"constant-field")[
  Assume independence. In the invariant category $cal(B)(*)$ the object $W$ is simple and
  $ K_(star) = End_(cal(B)(*)) (W) $
  is a commutative field containing $K$. Every distinguished subspace over every experiment is stable under the componentwise action of $K_(star)$. There is an equivalence of symmetric tensor categories
  $ cal(B)(*) iso "finite-dimensional vector spaces over" K_(star). $
]

#proof[
  A subobject $S$ of $W$ over $*$ is an invariant unary subspace. Since $* tensor * = *$, the array condition gives $S star S=S$. By #xr("sat-indep") its rank equals its square. It is therefore zero or one, and strictness gives $S=0$ or $S=W$. A nonzero endomorphism of $W$ has zero kernel and full image, so $K_(star)$ is a division ring.

  For $D,E in K_(star)$ take the graphs $Gamma_D,Gamma_E$. Both have rank one. The array space $Gamma_D star Gamma_E$ has rank one, and projection to the upper left cell is injective. Consequently this projection is onto $W$. Its arrays must have the form
  $ mat(w,E w;D w,D E w), quad D E w=E D w. $
  Every $w$ occurs. Thus the two endomorphisms commute. The scalar graphs give the asserted embedding of $K$.

  More generally $S star Gamma_D$ projects injectively to its first column in $S$ with rank $r(S)$. The projection is onto, so the second column proves stability under $D$. Applying this to graphs shows that all arrows are $K_(star)$-linear.

  A finite sum of copies of a simple object in an abelian category is semisimple. In this case one can argue directly. A simple coordinate summand either lies in a given subobject or meets it trivially. In the second case project away from the summand to embed the subobject in a smaller sum, and in the first split off the summand. Induction yields the result, and the same conclusion for quotients follows by splitting or the dual argument. Hence $Hom(W,-)$ is an equivalence to finite-dimensional $K_(star)$-spaces. The external product sends $W,W$ to $W$, and its action on two scalar graphs is composition by the array calculation. By additivity the equivalence identifies the product with ordinary tensor product.
]

This argument identifies the coefficients of the category after descent. It does not identify them in advance with the field used to write the original matrices. That distinction will matter in comparisons of realizations.
== Can the field grow? <sec-example-constants>

The following example is about independence alone. It precedes any requirements on the marginal distributions of the steps. It is useful to see exactly what extra hypotheses will have to do.

#thm([Prescribing the constants],key:"prescribed")[
  Let $C slash K$ be a field extension generated by at most as many elements as there are real numbers. There is an independent rank as in #xr("independent-rank") whose field $K_(star)$ in #xr("constant-field") is $C$, even when using completion before descent.
]

#proof[
  On a finite experiment $A$ take one two-dimensional $C$-space for each nonconstant partition and put
  $ V_A = ⨂_(X!=0) C^2. $
  All tensor products in this construction are over $C$. An empty tensor product is $C$. A refinement embeds the list of old factors into the new list. A subspace of $V_A^n$ is pulled back by tensoring it with the full product of the extra factors, after a permutation of axes.

  Choose a list of lines $L_t subset.eq C^2$ indexed by positive reals that contains the two coordinate lines, the graph of the identity between them, and the graphs of multiplication by every member of a generating family of $C slash K$. For $x=t u(X)$, $X!=0$, assign to its flag the steps
  $ U(x,a)=cases(V_A & a<=-1,
      L_t " in factor " X " and all other factors full" & -1<a<=0,
      0 & a>0). $
  For every other flag use the zero flag's prescribed jump at zero. Pullback preserves these prescriptions, as no strict step of a partition chain disappears under a surjective refinement. Evaluate all formulas in these spaces and normalize their $C$-dimensions by $dimm_C V_A$. Flatness of tensor product over $C$ gives refinement invariance. For independent experiments the nonconstant partitions pulled from the two sides are disjoint lists. On the corresponding tensor factors the row and column conditions cut out exactly the ordinary tensor product of the two subspaces, with all unused factors left full. This can be seen by choosing vector-space complements. Thus ranks multiply.

  Over any nontrivial experiment, use one factor with its two coordinate subspaces $P,Q$ and graphs $D,E:P arrow.r Q$ of the identity and of multiplication by a given generator $c$. The graph of the endomorphism which is $D^(-1) E$ on $P$ and $E D^(-1)$ on $Q$ is a linear question. Concretely one can require the two components of each vector to have sum the vector, impose membership of the components in $P,Q$, and use the two given graph lines as subspaces of $P+Q$ to relate them. This endomorphism is multiplication by $c$ on all of $V_A$. Its descriptions on any two factors agree after pullback to a common refinement, since they are the very same scalar on the tensor product. Hence its graph descends to $*$. Field operations give the inclusion $C subset.eq K_(star)$.

  We must exclude further scalars in the completion. Let $G$ be a global endomorphism graph and approximate it within $eps$ in rank distance by a subspace $S subset.eq V^2$ at a finite block of dimension $d=dimm_C V$. The vertical part of $S$ has dimension at most $eps d$ and the first projection has codimension at most $eps d$ by #xr("rank-calculus"). Choose a complement to the vertical part in $S$ and extend the resulting graph arbitrarily on the missing inputs. This gives the graph of some $C$-linear matrix $M$ on $V$, at normalized distance at most $2eps$ from $S$. This auxiliary graph need not itself be distinguished.

  Move the block onto a disjoint copy. The two distinguished copies of $S$ are at distance at most $2eps$, since each is within $eps$ of the same invariant element $G$. On the finite product, the two auxiliary graphs therefore have normalized distance at most $6eps$. The distance of two graphs is twice the normalized rank of the difference, so
  $ rankop(M tensor 1 - 1 tensor M) <= 3 eps d^2. $

  Over an algebraic closure, write $b$ for the largest geometric eigenspace dimension of $M$. The kernel on the left has dimension at most $b d$. Indeed on a Jordan block of length $j$ in the second variable, each component in a solution is determined successively by one initial vector in $kerop((M-lambda)^j)$, a space of dimension at most $j b$. Sum over the blocks. Thus some eigenvalue has eigenspace of dimension $b>=(1-3eps)d$. For $eps<1 slash 6$ this eigenvalue is in $C$. The rational canonical form proves this even in the inseparable case, since at least $b$ cyclic summands must have annihilator divisible by the minimal polynomial of that eigenvalue. If the degree were at least two, the total dimension would exceed $d$.

  The matrix $M$ thus differs from a scalar of $C$ in rank at most $3eps d$. Returning to distinguished graphs shows that $G$ lies within $9eps$ of a scalar graph of $C$. Distinct scalar graphs have distance two. For $9eps<2$, the two graphs over the point must already agree by the field property of #xr("constant-field"). This proves equality.
]

#rem([A test for a scalar invisible over $K$])[
  Take $K=QQ$, $C=QQ(sqrt(2))$. A single two-outcome experiment supplies four steps whose incidence relations recover multiplication by $sqrt(2)$. The scalar can then be used without naming the experiment. This is why the statement about the one-point experiment before descent in #xr("ch-realization") has to be distinguished from #xr("constant-field").
]

#problems[

#exercise([The equality of the two orders])[
  Verify the four-block argument for two maps of subquotients explicitly. Track how adding elements of $S_0 star T+S star T_0$ changes the final block.
]

#exercise([The diagonal example])[
  Over $A$ take $W$ to be the space of $K$-valued functions on a uniform refinement. Interpret each unary question by a subset of the sample and take the normalized pointwise rank. Describe sufficient equivariance conditions for this to define an independent rank. Compute its constants.
]

#exercise([Dropping the rank identity])[
  In which steps of the proof of #xr("constant-field") does one need independence for unary subspaces, and in which does one need it for higher arities?
]
]
