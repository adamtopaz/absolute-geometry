#import "style.typ": *

= A single system for all flags <ch-passage>

#intro[The finite lattices of the last chapter give exact local pictures. A general matrix can use flags which do not admit common coordinates. We return to the whole strip rank, using its realization just once for each sample. Every separate direction can then be recovered by an intersection. This gives a rank for all linear questions, and will let us formulate the remaining independence problem precisely.]

== From a positive ray to a filtration <sec-flag-step>

Assume a spectral plane and use the width-one rank of #xr("strip-rank") with rational coefficients. Fix one experiment and realize this rank on *all* its positive observation flags by #xr("relative-representation"). Put
$ B=K(0,0), quad A(x,c)=S(x,c) or B, quad W=A(0,0) slash B. $
By the scalar law at the zero flag, $W$ has mass one. We shall write $A(x,c)$ also for its image modulo $B$ when doing calculations over this bottom. Given a flag $x$ define
$ R_x (b;c)=⋀_(y>=0) A(y x,c-y b), quad F_x (b)=R_x (b;0). $
Only nonnegative dilations of *one* observation flag occur. The notation $R_x$ uses a real height as its second argument throughout this chapter. A single flag is represented in a Euclidean family on its chain by #xr("chain-extension"). Thus the rank distances and the limits in this formula can be computed on that chain, by #xr("bounded-size").

#thm([The rank on all experiments],key:"whole-rank")[
  With $U(x,b)=F_x (b)$ inside $W$, dimensions of linear questions give a rank over $QQ$ in the sense of #xr("rank-axioms"). It is intrinsic to the numerical strip ranks, invariant under every refinement. It has the following features.

  + On each distributive lattice with modular entropy it agrees with #xr("point-rank") on all questions using flags in that lattice.
  + The $F_x$ are centered Gaussian filtrations. For two flags on a common chain their pair law has covariance $integral_0^infinity l_x l_y dif h$, including the case of singular covariance matrix.
  + For flags $x,y$ on independent samples one has
    $ F_(x ⊕ y)=F_x joinP F_y, quad
       d(F_(x ⊕ y),F_x)^2=e(y). $
]

#proof[
  We spell out the transfer. Every calculation with finitely many terms in finitely many rays uses spaces over $B$, bounded in dimension. For the meets include the term at $y=0$ from the start. On one ray the linear questions defining these finite meets have the same ranks as in a Euclidean realization by #xr("bounded-size"), hence give the same limits. In fact the terms vary continuously on the ray in rank distance so the nonnegative rational parameters suffice. This continuity follows from their dimensions and their two-column sums, which have the Euclidean ranks. Therefore the countable decreasing approximations can be chosen using just these parameters for every occurrence of the ray.

  After taking limits, a linear question in $W$ uses only sums, intersections, images and inverse images bounded by powers of $W$. All are continuous in the corresponding finite intervals. Thus all the numerical answers are determined by the strip ranks on the labels actually used. They agree across refinements by #xr("strip-laws"). The zero flag gives $W$ at nonpositive thresholds and zero at positive thresholds by the height law and nesting. The other flags have decreasing cuts by construction. Hence universal inclusions of #xr("pp") hold, and rank-nullity and the remaining rank axioms follow from #xr("finite-relative").

  For a lattice as in the first assertion, #xr("ideal-extension") represents every finite list of labels from the rays simultaneously, including the zero label. Transfer now gives #xr("point-rank"). The Gaussian assertion follows by #xr("strip-normal") on chains. For the last assertion use the orthogonal representation in #xr("chain-extension") of the two rays and the ray of their joint flag. The sum identity holds in that family by #xr("strip-normal"). It transfers by finite grids for the filtration sum and continuity as in #xr("tilted-pair"). The distance follows from the same pair law.
]

In particular the metric on these filtrations is bounded by the intrinsic flag distance $d_0$, since straight lines in each chain cone are isometric. Unlike the scalar strip calculation of #xr("strip-bounds"), the present construction measures distance by comparing two actual filtrations in the same lattice. Outside a common Euclidean family we have made no identification of these two quantities.

#cor([The coefficient category],key:"strip-category")[
  On the rational experiment site this rank gives the abelian categories and exact refinement functors of #xr("abelian"), as well as the invariant version of #xr("descent-lattices"). On a finite lattice as in #xr("point-rank") all dimensions of finite presentations are given by Gaussian integrals of ordinary dimensions.
]

#proof[
  The category construction uses the rank axioms, including invariance on common refinements. The second assertion is the first part of #xr("whole-rank").
]

== What independence still requires <sec-remaining-rank>

There are three statements involving two independent samples.

+ The numerical ranks of Kronecker products of labeled matrices multiply, by #xr("strip-product").
+ One step on each side has intersection dimension the product of the two dimensions, by orthogonality and #xr("strip-normal").
+ For any two linear questions $P,Q$ on the separate samples, the array question should have dimension $r(P) r(Q)$.

The third statement is #xr("independent-rank"). The first two statements concern a more restricted class of operations. In the third one can first ask a system of linear equations about several incompatible observations on one side, with auxiliary variables eliminated, and do the same on the other before forming the array. A tensor product of the two original matrices need not by itself encode the eliminations.

#ex([The order of the quantifiers])[
  Suppose $P$ in one variable is the sum of two steps and $Q$ is also a sum of two steps on a second sample. The question $P star Q$ asks whether a single vector can be expressed as two sums, one on each side. A sum of the four pairwise intersections would give a simultaneous choice of both decompositions. To show equality by ranks one must control what can be gained by allowing the decompositions to be chosen separately.
]

The following elementary reduction describes the calculations we need. Call $M U$ an image of steps, with $U$ a product of steps and $M$ a rational matrix. Allow full and zero factors. An inverse image of steps has the form $M^(-1) U$.

#lem([Reduction to two forms of question],key:"simple-arrays")[
  To prove the array identity for a given pair of samples it suffices to prove it when each question is either an image of steps or an inverse image of steps.
]

#proof[
  Fix a question $Q$ on the second sample for which the identity holds against both forms on the first. By #xr("normal-form") an arbitrary question on the first has the form $M(U and kerop H)$. Write $D=mat(H;M)$. The spaces $U$, $U and kerop H$ and $U and kerop D$ are inverse images of steps. Apply $D$ on the first axis of $U star Q$. The image lies in $(D U) star Q$, and the kernel is $(U and kerop D) star Q$. By the assumed identities and rank-nullity the image fills $(D U) star Q$.

  Requiring the first rows of this image to vanish therefore maps $(U and kerop H) star Q$ onto $M(U and kerop H) star Q$ by the remaining rows. Subtract the size of the same kernel to prove the formula. This works first with $Q$ of either simple form. Interchanging the two samples then gives the result for every $Q$.
]

#source[In project 11, #raw("P/M64137.w142571.w882850") tests whether all the readings of the two flags are comparable. See #raw("P/M81527.lean") for the two vector constructions, #raw("P/M69998.lean") for renaming and #raw("P/M74161.w903551") for the passage to generated spaces. In #raw("P/M17294.v827334") the normal, addition and invariance fields correspond to #xr("whole-rank"). The product field is the third assertion discussed above. The local degrees and their simultaneous bound are further requirements.]

#problems[
#exercise([The zero flag])[
  Compute $R_0 (b;c)$ for all $b,c$. For a general flag $x$, use the same calculation on its chain to determine $mu(R_x (b;c))$.
]
#exercise([Two decompositions])[
  Give four lines in a two-dimensional vector space for which the sum of the four pairwise intersections in the example is zero and the intersection of the two sums is the plane. Explain which independent-sample assertion already fails for those lines.
]
]
