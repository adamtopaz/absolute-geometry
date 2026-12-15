#import "style.typ": *

= From ranks to an abelian category <ch-realization>

#intro[The elements of a completed lattice were obtained by taking limits of numerical measurements. Why should they still be realizable by actual subspaces? We build a faithful representation with witnesses for every existential condition. Graphs of maps then give an abelian category, and descent gives a second version in which symmetries of the sample have been taken into account.]

== A representation with witnesses <sec-realize>

Work at one experiment, and write $cal(L)_n$ for the completed lattices of #xr("lattice-complete"). We will also apply the argument to directed unions along coordinate refinements, followed by completion. All identities of finite linear operations persist in such a union and in its completion.

#thm([Concrete realization],key:"realization")[
  There is a $K$-vector space $V$ and for every $n$ an order embedding of $cal(L)_n$ into the lattice of subspaces of $V^n$. The embeddings preserve zero, the whole space, finite sums and intersections, and images and inverse images under scalar matrices. In particular one can interpret $W$ as $V$ and each step $U(x,a)$ as a subspace of $V$, realizing the ranks on their generated subspaces.
]

The point is preservation of images. Membership in a projection must have a witness *inside* the space being built. Ordinary dimension of $V$ plays no part in the assertion.

#proof[
  Fix a failed inclusion $S subset.not T$ in arity $n$. We first construct one representation with a tuple in $S$ outside $T$. For a set of formal vectors $(v_i)_(i in I)$ keep, for each finite list $J$ of distinct indices, a constraint $P_J in cal(L)_(abs(J))$. The projection to any sublist $J'$ must be exactly $P_(J')$, and changing the order of a list changes its constraint by the corresponding permutation. Initially take $n$ formal vectors and $S$ with all its projections.

  For a scalar matrix $A$ declare the expression $A v_J$ to belong to $U$ when $P_J <= A^(-1)U$. The declaration is unchanged on enlarging the list, by the exact projection property. Suppose the declaration gives $A v_J in M U$. We wish to realize it by a tuple $y in U$ with $M y=A v_J$. Introduce new indices for the components of $y$. For every old list $D$ containing $J$ impose the new constraint
  $ braces((v_D,y) : v_D in P_D, y in U, M y=A v_J). $
  The braces use only intersections and inverse images under scalar matrices, hence have meaning in our lattices. Projection onto all old indices of this list gives
  $ P_D sect braces(v_D:A v_J in M U)=P_D. $
  Projection away from old coordinates outside $J$ commutes with imposing the extra conditions. This follows from the identity
  $ pi(P sect pi^(-1) Q)=pi(P) sect Q $
  for a coordinate projection $pi$, valid first on formulas and then by continuity. Therefore all old constraints are unchanged and projection to a list of new and old indices gives a well-defined constraint, independent of the auxiliary larger list. Two choices can be compared by passing to their union.

  Well order the current witness requests and perform these extensions successively. At a limit take the union, since each finite list has already appeared at one stage. Repeat for countably many rounds, including all requests newly available at the beginning of each round. Every request in the union involves only finitely many expressions, hence eventually has a witness.

  Take the free vector space on the final letters and divide by expressions declared to be zero. Such expressions form a subspace. Indeed on a common list, $A P_J=0$ and $B P_J=0$ imply $(c A+d B) P_J=0$. This implication follows from the universal inclusion
  $ (c A+d B)P subset.eq A P+B P. $
  The same reasoning proves that expressions declared to lie in $U$ form a subspace on tuples, and the declaration does not change upon adding declared zeros. Interpret $U$ by these tuples in the quotient.

  Meets and inverse images are respected by the definition. For $M U$, one inclusion for the image follows from the declarations and the reverse follows from the added witnesses. Direct sums are intersections of inverse images, and sums are images of direct sums. The initial tuple belongs to $S$ and does not belong to $T$ since its constraint has never changed.

  Finally take the product of these representations over all failed inclusions. Scalar matrix images commute with products of vector spaces by choosing witnesses coordinatewise. A failed inclusion is still detected by placing the separating tuple in its component and zero elsewhere. This proves faithfulness.
]

#rem([Infinite joins])[
  In this representation the supremum of a family is the least *distinguished* subspace containing it. It need not be the algebraic sum of the underlying subspaces. Only the finite linear operations were used in #xr("realization").
]

== Graphs and subquotients <sec-graphs>

Define $cal(A)(A)$ as follows, restoring the sample $A$. The objects are quotients $S slash S_0$ with $S_0<=S$ in some $cal(L)_n (A)$. Write $W$ for the object of the full unary space. We use the same notation for a distinguished subspace and the corresponding object with denominator zero.

#defn([Arrows],key:"graph-arrow")[
  An arrow $S slash S_0 arrow.r T slash T_0$ is a distinguished subspace $G<=S ⊕ T$ which projects onto $S$, contains $S_0 ⊕ T_0$, and satisfies
  $ G sect (0 ⊕ T)=0 ⊕ T_0. $
  Its interpretation in #xr("realization") is the full inverse image of the graph of a linear map on the two quotients.
]

For composition, intersect two graphs over the middle coordinates and project away those coordinates. To add arrows use their graphs with a shared input and add the outputs. These operations are finite constructions by the operations on the lattices. The representation proves that they give the indicated maps on quotients. In particular the category is $K$-linear and has direct sums given by the evident formula.

#thm([The category of coefficients],key:"abelian")[
  The category $cal(A)(A)$ is abelian, with a faithful exact functor to $K$-vector spaces. The function
  $ r(S slash S_0)=r(S)-r(S_0) $
  is additive on short exact sequences and positive on every nonzero object. The subobjects of $S slash S_0$ are the interval $[S_0,S]$. Each change of experiment gives a faithful exact functor preserving ranks.
]

#proof[
  For a graph $G$ put $N=braces(s:(s,0) in G)$ and $I="pr"_T (G)$. Both are distinguished. The kernel is $N slash S_0$, the image $I slash T_0$ and the cokernel $T slash I$. For example a map into $S slash S_0$ killed by $G$ has its graph contained in the product with $N$, so factors uniquely through $N slash S_0$. A graph out of $T slash T_0$ killing $I slash T_0$ already contains the indeterminacy required for an arrow out of $T slash I$. The induced map $S slash N arrow.r I slash T_0$ is an isomorphism with inverse given by transposing the graph. This proves the abelian category axioms and exactness of the faithful representation.

  Projection in the two directions gives $r(G)=r(S)+r(T_0)=r(I)+r(N)$. This proves additivity since the formulas apply to every map. Strictness of rank proves positivity. The description of images gives the classification of subobjects, including their order. Finally pullback at a refinement is injective on graph lattices, respects all finite operations and preserves rank. This gives the last assertion.
]

#ex([A scalar calculation])[
  At the one-point experiment $*$ the only observation flag is zero. Linear equations then have only scalar coefficients, and elimination identifies the distinguished subspaces with ordinary subspaces of $K^n$. Their ranks are ordinary dimensions by choosing bases. Distinct subspaces have distance at least one, so completion adds no new ones. Thus $cal(A)(*)$ is the category of finite-dimensional $K$-spaces. This calculation precedes descent.
]
== Completing before descent <sec-complete-descent>

For some purposes it is important to allow any subspace that depends only on an experiment in the sense of symmetry. We now give a precise version. Use the universal sample and group of #xr("sec-universal-stream"), and put
$ cal(L)_n^infinity = "completion of " colim_I cal(L)_n (U_I). $
The colimit is an increasing union of isometric copies after identification along projections. All the rank identities, the finite operations and #xr("realization") hold on its completion. The group $G$ acts by isometries preserving these operations.

#defn([Invariant subspaces over a sample],key:"saturation")[
  For $u in cal(X)_A$ set
  $ cal(D)_n (A)= (cal(L)_n^infinity)^(G_u). $
  Equivalently take equivariant maps from $cal(X)_A$ into $cal(L)_n^infinity$. The second description makes choices of $u$ immaterial and gives the pullbacks in $A$.
]

Only elements with open stabilizer occur in these fixed sets. Thus we can apply #xr("exp-equivalence") to the discrete $G$-set formed by those elements, even though a general point of the metric completion may have no open stabilizer.

#prop([Descent of the distinguished lattices],key:"descent-lattices")[
  The $cal(D)_n$ are sheaves of complete ranked lattices containing $cal(L)_n$ isometrically. The graph construction on them gives abelian categories $cal(B)(A)$ with the properties of #xr("abelian"). Morphisms between pulled-back objects satisfy descent, as do subobjects of a fixed object.
]

#proof[
  The sheaf property follows from the equivariant description. Fixed sets are closed because each action map is an isometry. All lattice operations, including arbitrary joins, respect the symmetries and hence restrict to them. A section of $cal(L)_n (A)$ pulls back along $u$ on any block presenting it. Its image is invariant under $G_u$ and independent of the block. The map is isometric by refinement invariance. For graphs use the faithful realization on $cal(L)^infinity$. The proof of #xr("abelian") applies since all finite constructions stay in the fixed sets. Given descent data for a subobject or graph, the corresponding lattice element descends. Each required equality can be checked on the cover by injectivity.
]

We distinguish three constructions. A linear question over $A$ may be completed in the rank metric there. Its presheaf can be sheafified by descent from a finite refinement. In #xr("saturation") even the completion of the whole union is formed before requiring invariance. There are natural injections from the first construction to the second and from the second to the third. For the latter, use the same fixed-point description on the uncompleted union. We do not need equality of these three constructions.

#rem([What is being descended])[
  The assertion concerns named subobjects and arrows between objects already on the base. An arbitrary family of abstract isomorphisms on a cover can require descent of the objects themselves. One can pass to the associated stack for that purpose. The subspace calculations in this book require only the graph and subobject descent just proved.
]

#problems[

#exercise([Detection on one sample])[
  Show that a scalar identity involving finitely many ranks is valid on all the experiment lattices if and only if it is valid on the corresponding finite-coordinate expressions on $Omega$. Explain which continuity is needed to extend such an identity to the full completion.
]

#exercise([A unit of rank one])[
  Prove that $W$ generates $cal(A)(A)$ under finite direct sums and subquotients. Give an example in which it has proper nonzero subobjects, so that the condition $r(W)=1$ says nothing by itself about simplicity.
]

#exercise([A graph inverse])[
  Write out the graph of the factorization through the cokernel in #xr("abelian"). Check directly that the composite of the induced isomorphism $S slash N arrow.r I slash T_0$ with the transposed graph is its identity relation.
]
]
