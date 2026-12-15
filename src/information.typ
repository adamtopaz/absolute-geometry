#import "style.typ": *

= When observations have common coordinates <ch-information>

#intro[The entropy of the largest common observation of two variables looks like a possible inner product. It is often indefinite. We characterize the finite lattices on which it is positive semidefinite. In the positive case the same coordinates work for every matrix with labels in that lattice. The answer depends on the logical operations on the observations as well as on their probabilities.]

== The matrix of common entropies <sec-meet-entropy>

Work on a finite experiment with positive probabilities. Let $cal(L)$ be a sublattice of its observation partitions, including the constant $0$ and full $1$. One can always adjoin these. Write $X and Y$ for the finest partition determined by both and $X or Y$ for the joint observation. The distinction between these operations and conjunction or disjunction of events is important. We are working with whole partitions.

#defn([Common entropy],key:"common-entropy")[
  Form the real symmetric matrix $K$ indexed by the lattice and the nonnegative numbers
  $ K_(X Y)=H(X and Y), quad
    I_(X Y)=H(X)+H(Y)-H(X or Y)-H(X and Y). $
  We say that entropy is modular on $cal(L)$ if all $I_(X Y)$ vanish.
]

By #xr("maximum-ent"), $I_(X Y)$ is the conditional mutual information of $X,Y$ given $X and Y$. Indeed this common observation is already a function of each. Thus modularity has a probabilistic test. For every pair, sampling conditionally independently over their common observation must recover their actual joint law.

#thm([Positivity criterion],key:"entropy-psd")[
  The matrix $K$ is positive semidefinite if and only if $cal(L)$ is distributive and entropy is modular on it. When these conditions hold, the rank of $K$ is the number of nonzero join-irreducible elements.
]

#proof[
  *Two tests for a negative direction.* On the free real space with basis $v_X$, use $K$ as the matrix of a symmetric form. For $J=X or Y$ and $T=X and Y$ put
  $ w=v_J+v_T-v_X-v_Y. $
  Its square is $-I_(X Y)$, by direct expansion. Thus positivity implies modularity and makes $w$ orthogonal to the whole space. Pairing with $v_Z$ yields
  $ H(Z and J)=H(Z and X)+H(Z and Y)-H(Z and T)
        =H((Z and X) or (Z and Y)). $
  The last equality uses modularity for $Z and X,Z and Y$. The partition on the right is coarser than $Z and J$, and entropy strictly increases on proper refinements. This proves distributivity.

  *Coordinates when both tests pass.* Call a nonzero element $P$ join-irreducible if $P=X or Y$ implies $P=X$ or $P=Y$. Let $scr(P)$ be the poset of these elements. Every element is a join of such elements by finite induction. In a distributive lattice $P<=X or Y$ implies $P<=X$ or $P<=Y$, by distributing $P and (X or Y)$. It follows that
  $ X |-> I_X=\{P in scr(P):P<=X\} $
  identifies the lattice with the lower sets of $scr(P)$ under union and intersection. Indeed the join of a lower set has precisely that lower set below it. This is the finite distributive lattice theorem.

  Let $P^-$ denote the join of all elements strictly below $P$. This is strictly smaller than $P$, by irreducibility. Give the coordinate $P$ the weight
  $ e_P=H(P)-H(P^-)>0. $
  Add the members of $I_X$ in any order in which predecessors come first. When $P$ is added its meet with the join of the preceding elements is exactly $P^-$. Modularity gives
  $ H(X)=sum_(P in I_X) e_P, quad
     K_(X Y)=sum_(P in I_X sect I_Y) e_P. $
  This exhibits a Gram matrix. The indicator vectors of $I_P$ and $I_(P^-)$ differ by the $P$th standard vector. They span, proving the rank assertion.
]

#rem([Detecting the obstruction by elimination])[
  In any finite lattice define $b_X$ recursively by $H(X)=sum_(Y<=X)b_Y$. For the incidence matrix $Z_(X Y)=bold(1)_(Y<=X)$ we have $K=Z diag(b_X)Z^t$. In a linear extension $Z$ is unitriangular. Thus the number of strictly negative eigenvalues is exactly the number of negative $b_X$. On a rational sample with common denominator $d$, each $exp(d b_X)$ is rational. Its comparison with one tests the sign without numerical logarithms, since $exp(d H(X))=d^d slash product_C m_C^(m_C)$ for the counts $m_C$ of the classes.
]

== From the Gram matrix to all linear questions <sec-ideal-lists>

Assume the conditions of #xr("entropy-psd"). A flag $x$ in $cal(L)$ gives a vector $xi$ whose $P$th coordinate is the duration of $P<=x(t)$. The weighted inner product of these vectors extends the common-chain pairing. The vectors are nonnegative and decrease weakly along the poset. Conversely every such vector gives a flag by taking the lower set of coordinates at least $t$ for $t>0$.

#thm([Simultaneous representation],key:"ideal-extension")[
  The flag vectors represent the strip rank of every matrix at width one in a single Euclidean family with weights $e_P$. In particular, writing $x,y$ for two such flags, the scalar with heights zero satisfies
  $ 2log N_((y,0))^((x,0)) (1)=sum_P e_P (xi_P-zeta_P)^2. $
  The right side also equals $d_0 (x,y)^2$.
]

#proof[
  We construct a product of coordinate sets into which the true list set embeds. The relevant issue is how small its image can be.

  *Coordinates for conditional lists.* Let $U_X$ be the class-list set for $X$ at a fixed sampling stage, so $log abs(U_X)=h_j (X)$. For $P in scr(P)$ the projection $U_P -> U_(P^-)$ has fibers of a fixed size, by permutation of the list places. Choose a bijection of each fiber with a set $Q_P$ of that size. A full list specifies one coordinate in every $Q_P$ by its reading of $P$. We claim that the reading of $X$ determines and is determined by exactly the subtuple indexed by $I_X$, in the sense of mutual recovery on the image.

  Indeed the reading determines all these coordinates. Conversely recover the readings of $P$ in the order used above. We can form the reading of $P^-$ from earlier ones since it is their appropriate join. The coordinate in $Q_P$ then recovers the reading of $P$. Taking the join recovers $X$. For $X=1$ we obtain an injection
  $ Omega -> product_(P in scr(P)) Q_P. $

  *The density.* By #xr("list-entropy") each coordinate size satisfies
  $ log abs(Q_P)=h_j (P)-h_j (P^-)=2^j e_P+O(j+1). $
  For every $X$, the sum of these logarithms over $I_X$ differs from $h_j (X)$ by $O(j+1)$ by the entropy decomposition. For the top this says that the logarithm of the density of the image is $O(j+1)$ in absolute value. For other elements it says that replacing the corrections by the product corrections costs $O(b_j (j+1))$ on each fixed flag.

  *All matrices at once.* On the unrestricted product give an index with flag $x$ the readings of the coordinates $P$ in $I_(x(t))$ at level $t$. The coordinate permutations act transitively on the product and are symmetries of the array. Restrict to the image of $Omega$. After reindexing, the preceding mutual recovery gives exactly the required readings. By #xr("density-law") the loss after normalization is $O(b_j (j+1))$ since the full list is read at both endpoints. This vanishes. Apply #xr("coordinate-extension") on the unrestricted product to conclude.

  Finally the segment joining the two vectors stays in the cone of order-reversing nonnegative functions on $scr(P)$. It crosses only finitely many regions of constant weak ordering of coordinates, counting a persistent tie as a single group. Each piece is a chain segment with the prescribed length element. This gives $d_0$ at most the displayed norm. The reverse inequality is #xr("strip-bounds"), which even allows broken lines going outside the sublattice.
]
== A converse using only scalars <sec-scalar-obstruction>

#cor([Common Euclidean coordinates],key:"distributive-family")[
  Suppose entropy is modular on $cal(L)$. The following conditions are equivalent.

  + The lattice is distributive.
  + All its flags are represented in one Euclidean family of matrix ranks.
  + For its unit flags and the zero flag there are Euclidean vectors $v_X$ such that
    $ norm(v_X-v_Y)^2=2log N_((u(Y),0))^((u(X),0)) (1) $
    for every pair.
]

#proof[
  The first two implications follow from #xr("ideal-extension") and the scalar law. Conversely consider just $0,X,Y,X and Y,X or Y,1$, discarding coincidences. This is a distributive sublattice, consisting of at most one square with chains above and below. Therefore the right side in the third assertion is $H(X)+H(Y)-2H(X and Y)$ by #xr("ideal-extension") on this small lattice. Translate $v_0$ to zero. The Gram matrix must be $K$. Apply #xr("entropy-psd") on the whole lattice.
]

#ex([Independent pairs with no common coordinates])[
  Let $A,B$ be two independent fair bits and $C=A+B$ modulo two. The three binary questions, the constant question and the full observation form a five-element lattice. The join of any two distinct binary questions is full. Each such pair is independent. In bits the matrix on the three questions and the top is
  $ mat(1,0,0,1;0,1,0,1;0,0,1,1;1,1,1,2). $
  Its determinant is $-1$. Pairwise, every square has exactly the expected Euclidean coordinates. Jointly, the three directions would be orthonormal, while a vector of squared length two would have projection of length one onto each. This example separates the two tests in #xr("entropy-psd").
]

#ex([A distributive lattice with a probability obstruction])[
  Use the two fair bits agreeing with probability $3 slash 4$ from #xr("sec-couplings"). The lattice generated by these questions is a square. The common observation is constant and the joint entropy is strictly less than $2 log 2$. The vector $w$ in the proof of #xr("entropy-psd") has strictly negative square. This excludes the kernel of common entropies. The converse in #xr("distributive-family") has a modularity hypothesis and gives no such exclusion for other choices of inner products.
]

A probabilistic consequence is worth keeping in mind. On a lattice passing the two tests there is a centered Gaussian process indexed by the observations with covariance $H(X and Y)$. Use independent real standard normals $Z_P$ and take $sum_(P in I_X) sqrt(e_P) Z_P$. Conversely even a family of real random variables with this covariance forces the two tests. The construction of a linear filtration in the chapters that follow must work on every sample, including the parity example. It will specify laws for pairs without requiring a simultaneous law on a commuting family of all their cuts.

#source[The order-ideal description used above is Birkhoff's theorem. See J. L. Martin, #link("https://jlmartin.ku.edu/courses/math824-S15/LectureNotes.pdf#page=20")[_Lecture Notes on Algebraic Combinatorics_], Theorem 2.15. The entropy criterion and the passage to all matrices here use #xr("maximum-ent"), #xr("density-law") and #xr("coordinate-extension"). They extend the use of chains and independent samples in the arithmetic construction.]

#problems[
#exercise([A negative direction])[
  In a modular example where distributivity fails, choose $X,Y,Z$ witnessing failure in the proof of #xr("entropy-psd"). Find a negative vector of the form $w-t v_Z$. Give the minimum of its square over $t$.
]
#exercise([A probability tree revisited])[
  Identify the join-irreducibles of the tree of #xr("tree-extension"). Show that its node weights are their $e_P$. Prove that every tuple of coordinates is attained in this case, whereas for an independent pair of fair bits with exact counts the image in the product usually omits some tuples.
]
]
