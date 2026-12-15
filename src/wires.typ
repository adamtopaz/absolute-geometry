#import "style.typ": *

= The cost of a shared index <ch-wires>

#intro[At the beginning of the book a finite set was an alphabet of choices. A letter could be substituted for a variable wherever that variable occurred. We now ask how much it costs to make the same substitution at several different locations. Even the case of two locations leads to a metric. We shall need four to see a specifically planar phenomenon.]

== Local linear operations <sec-tensor-operations>

Let $I$ be a finite set of locations. For now $abs(I)>=2$. A tensor over $QQ$ with these locations is an array $T(x)$ indexed by $x in product_(i in I) A_i$, for finite sets $A_i$. It represents a vector in $⨂_i QQ^(A_i)$. We use the words *leg* for an index and *alphabet* for its set of possible values. A local operation at $i$ is any linear map on that factor. Write $S prec.eq T$ if there are rational matrices $L_i$ such that
$ S(y) = sum_x T(x) product_i L_i (y_i,x_i). $
This order of the arguments makes a supplied tensor the larger one. We call $S$ a restriction of $T$. A sequence of operations at the same location is allowed, since one can compose its matrices.

The product $T U$ has alphabet $A_i times B_i$ at each $i$, and entries $T(x)U(y)$. Write $T^n$ for the product of $n$ copies. To take a *direct sum* $T ⊕ U$, use $A_i ⊔ B_i$. Use $T$ if all letters are from the first block and $U$ if all are from the second. The remaining entries are zero. In particular, the block label is shared. We write $m dot T$ for a direct sum of $m$ copies and reserve $lambda T$ for scalar multiplication. If $lambda != 0$, multiplying by $lambda$ has no effect up to mutual restriction.

#defn([Shared letter],key:"diagonal-tensor")[
  For $emptyset != J subset.eq I$ and an integer $q>=1$, set
  $ Delta_J (q) = sum_(j=1)^q ⨂_(i in J) e_j . $
  Unless otherwise indicated, put the vector $1 in QQ$ at unused locations. For $J={a,b}$ we write $W_(a b) (q)$ and call this tensor a *wire*. Its matrix between the two ends is the identity.
]

One can use a wire to move an index. If $T$ carries a $q$-letter index at $a$, take its product with $W_(a b) (q)$. At $a$ apply the pairing $e_i tensor e_j mapsto bold(1)_(i=j)$ to the index and the new wire end. The other end at $b$ now carries the old index. This example explains why pairing two legs at one location is an allowed operation. The two factors there belong to one vector space.

If the legs form a finite set $V$ with a map $x:V -> I$, group all legs over each $i$. The resulting alphabet at $i$ is the product over the fiber, a singleton for the empty fiber. Regrouping along a second map composes the first map with it. Every old operation remains legal. The new operations can mix indices in ways that were previously impossible. For instance one can now contract a pair whose legs have come together.

== Spectral points <sec-spectral-points>

Modulo mutual restriction the two operations make a commutative semiring. Indeed, changing alphabets by bijections has no effect, the zero padding in any unused slots can be removed, and distributivity follows by separating the two blocks. The unit is the scalar $1$ with singleton alphabets. Products of local matrices prove compatibility with the product, and block matrices prove compatibility with the direct sum.

#defn([Strassen spectral point],key:"spectral-point")[
  A spectral point $phi$ is a monotone homomorphism from this semiring to $RR_(>=0)$ preserving $0$ and $1$. For $a>=0$ use the value
  $ F(T)=a log phi(T) quad (T != 0), quad F(0)=0. $
  The last convention agrees with the arithmetic archive. Formulas involving the logarithm or its exponential will always exclude zero terms.
]

Every nonzero array supplies the unit by selecting one nonzero entry. Conversely a sum of $r$ pure tensors is a restriction of $Delta_I (r)=r dot 1$. Thus $1<=phi(T)<=rankop(T)$ for $T != 0$, using ordinary tensor rank. In particular the space of spectral points is compact in the topology of pointwise convergence. Take numbered alphabets, use the closed intervals supplied by these bounds and observe that the equations and inequalities defining a spectral point are closed.

#ex([A cut])[
  Divide $I$ into two nonempty parts. Flatten $T$ into a matrix by putting all legs from the first part in the row index and the rest in the column index. Its matrix rank is a spectral point. The product gives a Kronecker product and the direct sum gives a block diagonal matrix after zero rows and columns have been removed. A wire has rank $q$ across the cut and rank one on the same side.
]

Write $g(J)=F(Delta_J (2)) slash log 2$ and $d(a,b)=g({a,b})$. For a singleton $g$ is zero. Set $g(emptyset)=0$.

#prop([Length and transport],key:"wire-move")[
  For $q>=1$ we have $F(Delta_J (q))=g(J)log q$ and $g(I)=a$. The function $d$ is a pseudometric. Every tree of wires joining $J$, possibly through additional locations, gives
  $ "diam"(J)<=g(J)<=sum_(u v " in the tree") d(u,v). $
  For a tensor with alphabet sizes $q_i>=1$ placed first at $x=(x_i)$ and then at $y=(y_i)$ we have
  $ abs(F(T;x)-F(T;y)) <= sum_i d(x_i,y_i) log q_i . $
]

#proof[
  Products of equalities concatenate letters, and a larger alphabet supplies a smaller one. Compare $q^n$ to the two consecutive powers of two bracketing it and divide the resulting bounds by $n$. For $I$ use $phi(2 dot 1)=2$.

  Projecting unused legs against the all-ones covector gives any pairwise equality from the common equality. Conversely at each vertex of a tree require the incident letters to agree, emitting their common letter at vertices in $J$ and summing it out elsewhere. For each constant assignment on $J$ there is exactly one extension. This proves both bounds, including the triangle inequality by a path with two edges. Finally move each index using its wire and reverse the operation for the other inequality.
]

#cor([Size of a box],key:"wire-box")[
  Suppose the support lies in a product of sets of sizes $q_i>=1$. If $o$ is any location, then
  $ 0<=F(T;x)<=sum_i d(o,x_i)log q_i. $
  In particular at distance at most one from $o$ the value is at most the logarithmic size $N=sum_i log q_i$ of the box.
]
#proof[
  Project to the box. Padding with zeros gives the reverse restriction. A nonzero vector placed entirely at $o$ is equivalent to the unit. Apply #xr("wire-move").
]

== The price of a sum <sec-tensor-sum>

A sum of arrays in fixed spaces is a restriction of the direct sum, by merging the corresponding alphabets at each location. At first this gives an error involving $g(I)$. For a construction with many auxiliary locations the following refinement is crucial.

#prop([Restriction of a spectral point],key:"spectral-subset")[
  If $g(J)>0$, the rule $T mapsto exp(F(T) slash g(J))$ on nonzero tensors at $J$, extended by zero, is a spectral point on $J$. We evaluate $F$ by adjoining singleton legs. For every $J$, arrays $T_j$ with the same output spaces there satisfy
  $ F(sum_(j=1)^m T_j) <= max_j F(T_j)+ g(J)log m quad (m>=1). $
]

#proof[
  For the first assertion let $b=g(J) slash a>0$ and write $f(U)=phi(U)$ with singleton legs inserted. The only question is additivity of $f^(1 slash b)$ on direct sums formed just on $J$. For nonzero $U,V$ expand the $n$th power of their direct sum. Group the words by the number $k$ of copies of $U$. The block at $k$ has $f$-value
  $ binom(n,k)^b f(U)^k f(V)^(n-k). $
  Indeed its multiplicity produces a shared label on $J$. The value of the whole power is at least the largest such number, by selection. It is at most their sum, since sharing the additional label $k$ at all of $I$ suffices to make the required blocks on $J$. The largest summand in the expansion of $(f(U)^(1 slash b)+f(V)^(1 slash b))^n$ is between its sum and its sum divided by $n+1$. Taking $n$th roots in the two comparisons proves the assertion.

  Now merge the blocks and bound a sum of $m$ nonnegative reals by $m$ times their maximum. If $g(J)=0$, #xr("wire-box") gives zero throughout for nonempty $J$. A scalar has value zero as well. Zero summands may be omitted.
]

The same argument works with repeated locations. Grouping a direct sum there creates extra blocks with inconsistent labels. These have zero entries and can be removed. Thus the price of summing several constructions depends only on their final locations, even if they use quite different sets of auxiliary legs.

#defn([Spectral space],key:"spectral-space")[
  A spectral space is a metric space with compatible values on every finite placement, of the form of #xr("spectral-point") on every finite subset of positive diameter, inducing the prescribed wire lengths. Compatibility means invariance under insertion of singleton legs, reindexing and grouping at equal locations. Values at a single point are zero.
]

By #xr("wire-move") and #xr("spectral-subset") every scaled point gives a spectral space on the metric quotient. Conversely a list of positions in a spectral space gives all the rules for a value on that list, including the product law $F(T U)=F(T)+F(U)$ for nonzero arrays. These are the rules we shall use. The nontrivial existence problem is to realize a particular metric while retaining arithmetic constraints on which comparisons are allowed.

#source[For definitions and normalizations compare project 11, #raw("M64375.lean"), especially #raw("w048932") and #raw("v412880"). The pushforward there uses an entire tuple at each location. Only the components indexed by its fiber are used. Projecting away the other components or repeating the active entries gives the same value. For the spectral formulation see V. Strassen, _The asymptotic spectrum of tensors_ (1988), and §3 of OpenAI, #link("https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf")[_Arithmetic tensor geometry_]. We multiply its logarithmic values by $log 2$.]

#problems[
#exercise([A one-dimensional test])[
  For real positions $x_i$ integrate the logarithm of flattening rank over the cuts $x_i<=t$ versus $x_i>t$. Use zero for trivial cuts. Show that this gives wire distance $abs(x_i-x_j)$, the product law and the bound for a sum. Test additivity of its normalized exponential on a direct sum by placing two wires at $0,1$ and $1,2$ respectively.
]

#exercise([The cost of copying])[
  For three points with pairwise distances one, find the best lower and upper bounds for the cost of a shared bit supplied by #xr("wire-move") using only these three points. How does the upper bound change if the points are in the Euclidean plane and a fourth point is allowed?
]
]
