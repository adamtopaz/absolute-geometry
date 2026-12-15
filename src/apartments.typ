#import "style.typ": *

= Euclidean families of labels <ch-apartments>

#intro[Real observation levels have a preferred order. A word that records a refinement also records every preceding question. We shall temporarily allow any level, of either sign, for each coordinate of a word. This enlargement has two advantages. It supplies a convex function on a whole vector space and it lets us use different orders of disclosure in different parts of a probability tree.]

== The Euclidean extension problem <sec-euclidean-labels>

#defn([Euclidean family],key:"euclidean-labels")[
  Let $E$ be a finite-dimensional Euclidean space. Label columns and rows by pairs $(xi,c) in E times RR$, ordered by height for each fixed vector. A Euclidean family is a rank as in #xr("two-rank") with three additional properties.
  + Simultaneous height increments $u$ on the columns and $v$ on the rows scale rank by $exp(u-v)$.
  + The rank of a scalar is
    $ N_((zeta,f))^((xi,c)) (1)=exp(c-f+frac(1,2) norm(xi-zeta)^2). $
  + For each fixed nonzero matrix, the logarithm of rank is finite and jointly convex in all the vectors and heights.
]

This is a definition for the width-one normalization. A family of observation flags is *represented* by vectors if for every matrix with those flags as labels, at arbitrary heights, the strip rank agrees with the corresponding Euclidean rank. This condition concerns all matrices, even though its scalar part is particularly easy to recognize.

#lem([A shared coordinate system],key:"coordinate-extension")[
  Suppose for each $j$ we have a list set
  $ Omega_j = product_(i=1)^s Q_(i,j), quad
    lim_(j -> infinity) frac(log card Q_(i,j),2^j)=e_i>0. $
  Give $RR^s$ the inner product $sum_i e_i xi_i zeta_i$. Then there is a Euclidean family with the following interpretation. A vector $xi>=0$ records the $i$th coordinate of a list up to level $xi_i$. Use all coordinates with $xi_i>=t$ at level $t>0$. Matrix ranks constructed by #xr("strip-rank") with these readings and the corresponding corrections agree with this family.
]

#proof[
  Set $b=b_j$, $s_j=sqrt(b_j)$. Put full readings of the same list at $(-s_j,0)$ and $(-s_j,1)$. The column and row indices stay at $(0,0)$ and $(0,1)$. For a column labeled $(xi,c)$ record each coordinate $i$ separately at $(b xi_i,0)$ when that column is active. For a row $(zeta,f)$ use $(b zeta_i,1)$. More precisely, give each index and coordinate its own leg at the indicated position, using a blank if the index is inactive. These alphabets do not vary with the vectors. The entry for each list and active pair is the corresponding matrix entry.

  Use at the two indices the respective scores
  $ c-frac(b,2) sum_i xi_i log card Q_(i,j),
   quad -f-frac(b,2) sum_i zeta_i log card Q_(i,j). $
  Normalize the weighted value by subtracting $(1+s_j)log abs(Omega_j)$, exponentiate and take the same ultralimit as before. For the zero matrix set the answer to zero.

  *Scalar calculation.* Any fixed tuple of vectors eventually satisfies $b xi_i,b zeta_i>=-s_j$. Project to a single nonzero entry. The trapezoids have horizontal lengths $s_j+b xi_i$ and $s_j+b zeta_i$. After subtraction the normalized value is
  $ c-f+frac(1,2)sum_i (sqrt(1+b^2 (xi_i-zeta_i)^2)-1)log card Q_(i,j). $
  Thus the scalar law holds. These bounds on individual entries bound the logarithm for every nonzero matrix by the two estimates of #xr("sec-strip-matrix"). In particular convexity of the finite expressions, by #xr("weighted-motion"), passes to a finite convex function on the entire product of vector and height spaces.

  *Matrix laws.* Mixing columns of the same vector can be done by grouping their active letters at the common coordinate positions. The column index can be sent to these positions and the separate format restored for $O(b)$, as in #xr("move-matrix-index"). The index remains at abscissa zero, so the height rule and the first-coefficient argument are unchanged. On a block diagonal the block can still be read at the two indices, with coefficient one. The coefficient for all legs is $1+O(s_j)$, enough for additivity. The argument for rows uses the negative sign of the row height.

  *Agreement.* For nonnegative vectors start instead with the readings at the ordinary endpoints of the strip. The coordinate permutations within each $Q_(i,j)$ act transitively on lists by symmetries, preserving index scores. Apply #xr("left-extension") at cost exactly $s_j log abs(Omega_j)$. Move to separate legs by sending indices at cost $O(b)$. All intermediate copies can be removed and recovered on horizontal segments, including the full reading at zero. The increase from extending to the left was exactly the additional normalization. This proves agreement.
]

For the empty list of coordinates one uses a singleton list set and the zero vector space. The definitions still apply. In a nonempty product the particular names of the letters have no effect.

== Chains, trees and independent sums <sec-tree-families>

#cor([A chain and a product],key:"chain-extension")[
  On a chain of partitions the flag vectors with coordinates of #xr("flag-energy") represent the strip ranks. Two chains on independent experiments can be represented together in an orthogonal sum, including all the paired flags $x ⊕ y$ with vectors $(xi,zeta)$.
]

#proof[
  Complete each chain with the full partition and use #xr("list-entropy") and #xr("coordinate-extension"). For the product, #xr("independent-lists") applies even when the matrix itself is not a Kronecker product. Use the concatenated coordinate system on the Cartesian product of list sets. One factor may be the zero flag on any row or column.
]

Consider now a rooted tree of subsets of a sample $A$. The root is $A$, children partition their parent, each branching has at least two children, and the leaves are individual outcomes. A cut of the tree is a partition into nodes. The entropy assigned to an internal node $D$ is
$ e_D=p(D) H((p(C) slash p(D))_(C " child of " D)). $
A cut splits $D$ if within $D$ it distinguishes at least its children. For a flag of cuts let $xi_D$ be the last level at which $D$ is split, zero if it is never split. Thus $xi_D$ decreases weakly on moving away from the root.

#thm([Flags on a probability tree],key:"tree-extension")[
  All flags of cuts in a fixed tree are represented in a single Euclidean family with inner product
  $ ⟨xi,zeta⟩=sum_(D " internal") e_D xi_D zeta_D. $
  In particular the joint convexity and scalar laws hold for the strip rank even if different flags split incomparable branches in different orders.
]

#proof[
  For each node $D$ take the count $m_D$ of its outcomes in a list. At each internal node choose a list of its children with counts $m_C$ in $m_D$ places. Starting at the root, use these child lists to determine the outcomes in the original places, always reading the places that reach a node in their original order. The inverse operation records the child taken at each visit. This is a bijection between the list set and the product of the child-list sets.

  A cut records exactly the coordinates at the nodes it splits. The forward algorithm stops upon reaching a cell of the cut, and conversely the cut list determines every decision before stopping. The logarithm of the number of possible readings is therefore the sum of the logarithms of the corresponding alphabet sizes. Each size is the multinomial coefficient $m_D ! slash product_C m_C !$, whose logarithm divided by $2^j$ tends to $e_D$ by #xr("list-entropy"). This gives precisely the correction in #xr("coordinate-extension"), so we can apply that lemma.
]
#ex([Two different second questions])[
  On four equally likely outcomes, first ask whether the outcome is in $\{1,2\}$ or $\{3,4\}$. In the first branch we can then distinguish $1,2$, and in the second branch $3,4$. Write the coordinates in the order root, first child, second child. The weights of their squared lengths are $log 2$, $(log 2) slash 2$ and $(log 2) slash 2$. Consider the two unit flags
  $ (1,1,0) quad "and" quad (1,0,1). $
  Neither observation determines the other. The squared distance is $log 2$ and the scalar rank with heights zero is $sqrt(2)$. Their straight segment passes through $(1,1 slash 2,1 slash 2)$. This midpoint reveals both second questions at the lower levels and keeps only the common first question above them.
]

== Convexity in different chains <sec-mixed-chains>

Even if no common coordinates are available, we can prescribe a chain for each row and column independently.

#prop([Separate choices of chains],key:"mixed-convexity")[
  On a fixed nonzero matrix the logarithm of the strip rank is jointly convex in all the heights and flag coordinates when the chain for each index is fixed. No two indices need use the same chain. The result holds at any fixed width.
]

#proof[
  At a given sampling stage choose a prefix coordinate system on the same list set for each index separately. Put the full readings at the ordinary endpoints. For each index put a separate leg at the last position of each of its coordinates, with an inactive blank. By sending the index we can pass from the usual readings to this arrangement and back, with cost $O(b_j)$ at every fixed tuple of flags. Indeed all intermediate occurrences can be copied freely, and the grouping into prefixes is done only for the active index. The corrections are linear in the coordinates.

  For this array the coefficients and alphabets stay fixed on the whole product of chain cones. All positions and scores move affinely there. Apply #xr("weighted-motion") and pass to the ultralimit at the endpoints and the intermediate point of any segment.
]

The distinction between this convexity statement and a Euclidean family matters. The latter also identifies the scalar on a pair of vectors, even after extrapolation to negative coordinates. A separate choice of chain for each index alone gives no such identification.

#source[Compare project 11, #raw("P/M71855.w786512") and the structure #raw("P/M53265.w525525"). For signed positions with the full word moved left, see Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=98")[_An arithmetic system of measured subspaces_], Lemma 5.10. We used #xr("left-extension") for agreement. The tree statement applies the coordinate construction to conditional lists.]

#problems[
#exercise([Conditional lengths])[
  Modify the four-outcome example so the two branches have probabilities $p,1-p$ and both conditional laws are fair. Compute the two scalar ranks against the first question alone. What is the scalar rank between the two second questions?
]
#exercise([The tree from its cuts])[
  Show that the cuts of a finite tree form a distributive lattice. Recover the poset of internal nodes, ordered from the root downwards, from this lattice.
]
]
