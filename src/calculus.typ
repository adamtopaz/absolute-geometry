#import "style.typ": *
#let rel=math.op("rel")

= The index of a rational map <ch-calculus>

#intro[Our next aim is a global degree for a rational subspace. This is a different problem from computing the degree of a filtration. We want an additive height which pays for the failures of exactness at all finite primes. We begin by finding the identities those failures satisfy.]

== Images in two stages <sec-index-composition>

Use the comparison data of #xr("comparison-data"). Throughout this part a *finite subspace* means a finite rational question in the sense of #xr("pp") on the signed labels, considered up to rank distance zero. Its ordinary vector space dimension can be infinite. Its arity and its real rank are finite. These subspaces are closed under all the rational operations and permutations of the sample. Write $r(S)$ for rational rank.

At a prime $p$ abbreviate $P_p (S)$ to $P(S)$ where the prime is understood. Recall from #xr("sec-pp-height") that for an integer matrix $g$,
$ I_p (g,S)=rel(P(g S),g P(S)), quad
  I(g,S)=sum_p I_p (g,S)log p. $
The sum is finite by #xr("finite-height"). If $g$ and $g'$ act on disjoint coordinate blocks, then
$ I(g ⊕ g',S ⊕ S')=I(g,S)+I(g',S'). $
This follows from compatibility of pure representatives with direct sums. Coordinate permutations and more generally unimodular changes of integral coordinates have index zero since both the change and its inverse have the image inclusion of #xr("comparison-cuts").

#thm([The index chain rule],key:"index-chain")[
  For integer matrices $g,h$ of compatible sizes put $K=S sect kerop(h g)$. Then
  $ I(g,S)+I(h,g S)=I(h g,S)+I(g,K). $
  The same formula holds at each individual prime.
]

#proof[
  At a fixed prime let $A=g P(S)$ and $B=P(g S)$. Split the length of $B$ over $A$ into kernel and image lengths,
  $ rel(B,A)=rel(B sect kerop h,A sect kerop h)+rel(h B,h A). $
  Indeed insert $A+(B sect kerop h)$ between the two terms. Its increment over $A$ is the kernel term by modularity. It is the inverse image of $h A$ in $B$, so the remaining length is the image term by #xr("rel-profile").

  The two kernel profiles are $P(g K)$ and $g P(K)$. This follows from the pure pullback identity and $g K=g S sect kerop h$. For the second equality one can take a witness in $P(S)$ and impose the extra equation $h g x=0$. Thus the first term is $I_p (g,K)$. For the other term, the chain
  $ h A<=h B<=P(h g S) $
  gives $rel(h B,h A)+I_p (h,g S)=I_p (h g,S)$. This proves the identity. Multiply by $log p$ and sum.
]

In particular indices add for a composite which is injective on $S$. A matrix $g$ that is injective on scalar vectors is injective on the whole ambient object, since it admits a rational left inverse. For rectangular integer matrices, injectivity on integer vectors and on rational vectors are equivalent by clearing denominators.

== Projection to a set of coordinates <sec-two-groups>

Write a subspace in two groups of coordinates, $S subset.eq W^m ⊕ W^n$, and set
$ pi(x,y)=x, quad Q=pi S, quad
  K=braces(y:(0,y) in S). $
We call $K$ the coordinate kernel, with the redundant coordinates removed. It has the same pure representative as $S sect kerop pi$ after putting back the zero coordinates, by #xr("comparison-cuts"). Recall $r(S)=r(Q)+r(K)$.

#cor([Changing just the kernel coordinates],key:"index-kernel")[
  For any integer matrix $H$ on the second group, let $g=Id ⊕ H$ and let $pi'$ project to the first group in its target. Then
  $ I(g,S)+I(pi',g S)=I(pi,S)+I(H,K). $
  Furthermore $r(S)-r(g S)=r(K)-r(H K)$.
]

#proof[
  Use #xr("index-chain") with $h=pi'$ and $pi' g=pi$. On the kernel the map is $H$ with zero coordinates adjoined. The rank assertion follows by subtracting the two rank-nullity identities for the projections.
]

This formula will let us eliminate the second group of coordinates *first*. The projected subspace is unchanged throughout. When the second group has disappeared, its projection index has been included in the total exactly once.

#ex([A graph])[
  For an integral matrix $A$ on $S$ let $G$ be the graph of $A$ on $S$. The map $x |-> (x,A x)$ has index zero since projection onto the first group gives an inverse on the image. More explicitly both indices in #xr("index-chain") for the identity composite must vanish. Projection of $G$ to the second group has index $I(A,S)$, by the same rule since the graph embedding has zero index also on the kernel. Large indices can therefore be recorded by coordinate projections alone.
]

== Rational coefficients and the product formula <sec-rational-index>

#lem([Changing the multiplier],key:"index-multiplier")[
  For a nonzero integer $q$ and an integral matrix $g$,
  $ I_p (q g,S)=I_p (g,S)+v_p (q)r(g S), $
  $ I(q g,S)=I(g,S)+r(g S)log abs(q). $
]

#proof[
  The length of $P(g S)$ over $q P(g S)$ equals $v_p (q)r(g S)$ by #xr("pure") and #xr("purity-criterion"), since multiplication is translation down by $v_p (q)$. The length of $q P(g S)$ over $q g P(S)$ is the original index, as translation preserves relative length. Sum and apply the factorization of the integer $abs(q)$.
]

For a rational matrix $g$ define
$ I(g,S)=I(d g,S)-r(g S)log d $
with any positive integer denominator $d$. Define $I_p (g,S)$ similarly using $v_p (d)$ in place of $log d$. These numbers are well defined by #xr("index-multiplier") and a common multiple argument. The global sum over $p$ is absolutely convergent. Negative terms can occur only at the primes of the denominator.

#prop([Functoriality over the rationals],key:"index-rational")[
  The chain rule holds for rational matrices with the new convention. Moreover if $g in GL_m (QQ)$, then
  $ I(g,W^m)=log abs(det g). $
]

#proof[
  Clear denominators using $d$ for $g$ and $e$ for $h$. The corrections involving $log e$ agree since the final image is the same. The corrections involving $log d$ agree by
  $ r(g S)=r(h g S)+r(g K). $
  This proves the chain rule, and the same argument works locally. For an invertible integral matrix use the elementary divisor computation of #xr("sec-index") and sum the valuations of the determinant. A denominator contributes the factor $d^m$ to the determinant, exactly canceled by the rank correction.
]

The sign convention is fixed by the scalar $p$ on one whole coordinate. Its local index at $p$ is one, and its global index is $log p$. Its inverse has the opposite index.

#source[In project 11 the nonnegative local length, its real value and their adelic sums occur as #raw("M33392.w546686"), #raw("M32461.w884184"), #raw("M33392.w752167") and #raw("M32461.v918804"). The denominator correction occurs in #raw("M69642.w921249") together with the degrees of the kernel and image. The finiteness needed for the real-valued formulas follows here from the estimate of #xr("finite-height").]

#problems[
#exercise([Three stages])[
  Expand $I(k h g,S)$ using #xr("index-chain") in both possible orders. Identify the extra relation on the two nested kernels which proves that the expansions agree.
]

#exercise([One primitive direction])[
  Let $v in ZZ^m$ be a primitive nonzero column and $S=v W$. Compute $I(g,S)$ for an integral matrix $g$ in terms of the greatest common divisor of the coordinates of $g v$ when $g v!=0$. Treat $g v=0$ separately.
]

#exercise([A sum of subspaces])[
  Show that $I((Id,Id),S ⊕ T)$ is the weighted sum of $iota(P_p (S)+P_p (T))$. Compute the kernel and its two projection indices.
]
]
