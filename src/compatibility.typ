#import "style.typ": *
#let sat=math.op("sat")

= One geometry at all primes <ch-compatibility>

#intro[The construction has passed through several operations which need not commute in general. These include taking large independent products, forming a limit of signed flags, passing to a residue field and extending that field. We will arrange one system simultaneously, including the symmetries needed to compare prime sums and heights.]

== Repetition with signed weights <sec-signed-power>

Use the signed arithmetic rank of #xr("signed-product"). A finite question now uses a finite block and the full sample group acts after extending the block. The formula $T_c x$ of #xr("sec-weighted-repeat") is defined on signed flags for the same nonnegative coefficient lists of squared norm one. Repeating *all* coordinates of a common support in this way commutes with extension by zero. Permutations act on every copy.

#lem([Separate time translations],key:"separate-lifts")[
  Suppose all input flags of a presentation are sums $⨁_j x_(i j)$ over the same disjoint blocks $I_j$. In each block add a real constant $h_j$ to the time of every increment of every $x_(i j)$. The signed degrees $j(s)$ and $g_p (s)$ do not change.
]

#proof[
  Vary one $h_j$ along the whole real line. On each individual input the resulting realized filtration travels along a complete geodesic line or is constant. Indeed two choices of $h_j$ give distance $abs(h_j-h'_j)sqrt(H(1_(I_j)))$ by the chain calculation and #xr("convolution") on the other blocks. By #xr("pair-exact") the same is true in each local space. The argument of #xr("signed-limit") makes the image degree convex along the parameter, also at the trivial valuation. The degree is bounded below by the standard columns.

  To bound it above compare each input with the flag having just the time $h_j$ on $I_j$ and zero on the remaining blocks. The distance of that input from this common comparison flag is independent of $h_j$ by the chain calculation with zero and the convolution formula. Apply #xr("label-control") and the determinant formula #xr("local-single"), or #xr("J-rules") at the trivial valuation. A convex function bounded above on the whole line is constant. Vary each parameter in turn.
]

#thm([Simultaneous stabilization],key:"signed-stable")[
  From the signed rank one can obtain a signed arithmetic rank with the same pairings between realized labels, with Gaussian laws for *every* pair, and stable under all repetitions of #xr("stable-rank"). The stability holds also for the degrees at each prime. The signed time identities of #xr("signed-rank") and #xr("separate-lifts") persist.
]

#proof[
  Apply the transformation of #xr("rank-transform") to the signed rank and all local degrees. The chain covariance is preserved. This calculation does not require the two repeated flags to have comparable partitions on the whole product. In each individual copy the two flags are on one chain, and #xr("convolution") adds their pair laws with the corresponding dilations. Their common covariance is multiplied in total by $sum_i c_i^2=1$. Thus the transformed law on each original chain is the required Gaussian. For all pairs the same convolution preserves second moments and pairings.

  Independent addition commutes with the transformation by regrouping the copies. The sample symmetries, extension by zero, the elementary matrix laws and the adelic bound transport as in #xr("arith-transport"). Translating times by $h$ before repetition translates the times on copy $i$ by $c_i h$. These separate translations preserve both degrees by #xr("separate-lifts"). This also works with a list of independent supporting blocks.

  Now use $c_i=1 slash sqrt(i h_N)$ for $1<=i<=N$ as in #xr("harmonic-match"). Take a subnet converging in all ranks and all local degrees. Compactness applies as in #xr("rank-compactness") and #xr("arith-transport"), using finite block embeddings and permutations in place of arbitrary refinements. A common lift identity is an equality of numerical degrees, and passes to the limit. Chain identities and the product formula are recovered by calibration. The characteristic function argument of #xr("harmonic-stabilize") gives Gaussianity of every pair, including pairs of signed flags. The alignment of copies used there compares signed flags on the same original ray with nonnegative multipliers, so the error estimate is unchanged. Apply #xr("single-cut") to the ranks and #xr("label-control") to every local degree. This proves stability under separate repetitions of the indicated blocks.
]

We fix such a rank for the rest of the chapter. For brevity we again use $J,f_p$ for its real and local degrees. Take the completion of the union of all its finite-block rank lattices. At the prime $p$ use the same construction with the finite degree lattices and then form the profiles. Each operation used to form a pure representative of a generating cut is preserved under extending the block. Thus we have the maps $P_p$ and $modp_p$ on the universal completed rank lattices.

== Extending the residue field <sec-closed-residue>

We want coefficients in $Fbar_p$ as well as $FF_p$. In the band of width one, include as named predicates the reductions of *all* rational subspaces, even those obtained by completion. A finite list of scalar coefficients in $Fbar_p$ lies in some $FF_(p^d)$. Interpret a variable in $d$ coordinates over $FF_p$, a coefficient by its multiplication matrix, and each named predicate by $d$ parallel copies. Divide the resulting rank by $d$.

#prop([Residue symmetries],key:"residue-symmetries")[
  This construction defines a rank over $Fbar_p$, with the same ranks on the original band questions. Frobenius on all scalar coefficients preserves ranks. In particular for any rational subspace $S$ and matrix $V$ over $Fbar_p$,
  $ r_p (V^((p)) modp_p S)=r_p (V modp_p S), $
  where $V^((p))$ denotes entrywise $p$th power. All questions formed over $Fbar_p$ from the cuts of signed flags are stable under repetition of #xr("stable-rank").
]

#proof[
  The proof of #xr("rank-extension") uses no independence for the rank identity or for compatibility of bases and towers. It applies verbatim to the band, with its named predicates. A universal inclusion involving just the finite field coefficients can be tested by the finite construction of #xr("finite-pp"). Extending the finite field to its algebraic closure preserves and reflects the membership in that test. This gives the rank and the laws for the algebraic closure. Frobenius on the finite field is an invertible $FF_p$-linear change of coordinates, conjugating each multiplication matrix to the multiplication matrix of the $p$th power. It carries each repeated predicate to itself. This proves Frobenius invariance.

  For repetition, take the subsystem of labels given by sums over the prescribed blocks, including zero. It is closed under positive dilation. The equality of local degrees in #xr("signed-stable") applies to every anchored presentation in this subsystem, with the same repeated copies throughout. Hence every full formula of #xr("full-formula") has the same degree before and after repetition. The induced isometry of the generated finite degree lattices preserves the floors, the restricted operations and the translations. In each fixed band it preserves bounded monotone limits, in particular the limits in #xr("local-cut"). Therefore it carries the residue cuts to the repeated residue cuts. All linear operations in the band are formed by integral lifts with a floor, so their ranks agree too. Expansion into finite field coordinates proves the full assertion.
]

We use normalized extension here only to measure the indicated images and equations. Independence over an extended coefficient field is a stronger property, discussed separately in #xr("ch-extensions").

#cor([Metric comparison of flags],key:"residue-cone")[
  Reduction by $modp_p$ on all steps of a rational filtration gives a filtration of the same weight measure and a nonexpanding map of the filtration cones. The restriction to the generating signed flags preserves their entire pair laws, their independent sums and their time translations as in #xr("signed-rank").
]

#proof[
  Reduction is monotone and rank preserving, so the end conditions and left continuity are preserved by strictness of rank on nested steps. Reduction contracts the rank distance by #xr("defect-distance"). It thus contracts directed differences, since the difference between the two orientations is the difference of ranks. Use #xr("threshold-rel"). On two generating cuts #xr("pair-reduction") gives equality of the full upper tails. Whenever a third generating filtration is the midpoint of two such filtrations, its image must be their midpoint, by the three distances and geodesic uniqueness. Positive scaling commutes with reindexing cuts. Apply this to the independent sum and to a time translation on a common chain.
]
== Two bounds for a local pairing <sec-band-pairing>

For any real $a>0$ write $X[a]_"band"$ for the filtration obtained by taking each step to its pure representative and then to the band of width $a$. Use the length of the band divided by $a$ as rank. The band is a modular lattice with the filtration metric of #xr("ch-filtration"). There is no need to assign it a field of coefficients. As for reduction, the operation preserves the weight measure and contracts distance by #xr("defect-distance").

#thm([A band bounds the Busemann value],key:"band-pairing")[
  Suppose $Y$ has finitely many weights and each positive gap between consecutive weights is at least $a$. For every square-integrable $X$,
  $ ⟨X,Y⟩<=beta_X (L(Y))
     <=⟨X[a]_"band",Y[a]_"band"⟩. $
  Both inequalities also hold after centering. In particular, for integral weights of $Y$,
  $ ⟨X^circ,Y^circ⟩<= b_X (L(Y^circ))
       <= ⟨(modp_p X)^circ,(modp_p Y)^circ⟩. $
]

#proof[
  The lower bound is #xr("busemann-estimates"). For the upper bound first take $X=1_U$ and write $P=P_p (U)$. As in #xr("contact-busemann"), the difference from the lower bound is the degree loss for $R_j=P+Q_j$, where $Q_j$ are the pure representatives of the cuts of $Y$ at its increasing weights $y_j$. Compute the actual degree by adjoining terms in order of increasing height. Before adding $R_j [y_j]$ the preceding sum is contained in $O_(y_(j-1))$. Thus this step adds at least $F_(Delta y_j) (R_j)$, whereas the pure construction gains $Delta y_j r(R_j)$. The total loss is bounded above by
  $ sum_(j=1)^l iota_(Delta y_j) (R_j)
    <=sum_(j=1)^l Delta y_j frac(iota_a (R_j),a). $
  Here $iota_t slash t$ decreases by convexity of $F_t$. By #xr("defect-distance") the fraction is precisely the excess of the intersection rank in the normalized band over the generic intersection rank of $U$ and $V_j$. Expanding $Y$ by its successive jumps therefore gives the upper pairing bound.

  For a general finite $X$ sum the single-step inequalities with the nonnegative coefficients of #xr("flag-degree"). The scalar term agrees everywhere. Use finite approximation, contraction of the band map and #xr("busemann-estimates") to pass to arbitrary $X$. Centering changes none of the gaps. The band of width one gives the last formula by #xr("residue-symmetries").
]

#cor([A bound by one integer],key:"integer-contact")[
  In unary rank let $X,Y$ be arbitrary square-integrable filtrations and $q$ a nonzero integer. Put
  $ [X,Y]_q=sum_(p ∣ q) log p dot b_X (L_p (v_p (q) Y^circ)). $
  Then
  $ log abs(q)⟨X^circ,Y^circ⟩<=[X,Y]_q
       <=log abs(q) norm(X^circ) norm(Y^circ). $
  If $Y$ has integral weights, the upper bound can be replaced by
  $ sum_(p ∣ q) v_p (q)log p dot ⟨(modp_p X)^circ,(modp_p Y)^circ⟩. $
]

#proof[
  For the lower bound use #xr("busemann-estimates") at each prime. For the first upper bound use the Lipschitz constant $norm(X^circ)$, the value zero at $O$ and the speed of the centered ray. Sum using $sum_p v_p (q) log p=log abs(q)$. The second upper bound follows from #xr("band-pairing") for finite integral weights. For unbounded integral weights clip at increasing integral endpoints. Both sides converge by #xr("rays") and #xr("residue-cone").
]

This bracket is exactly the cost of looking in the direction $X$ at the finitely many distances specified by the divisor of $q$. In the case of two generating labels the residue and generic pairings agree. For two one-step filtrations the difference from the lower bound is the truncated index calculated in #xr("sec-contact").

== Comparison with the arithmetic data <sec-structure-comparison>

#thm([Assembly of the comparison data],key:"comparison-data")[
  Starting with an arithmetic rank on fair bits with the common-chain Gaussian laws, one obtains the following data on the universal sample.
  + A complete rational rank generated densely by signed observation cuts, with independent products on disjoint blocks, the action of every finite block permutation and the symmetries of #xr("signed-stable").
  + At each prime a local lattice geometry with the entire space $cal(X)_1$ available, pure representatives in all arities, an action of the same group, and the ordered index inequality of #xr("ordered-index").
  + At each prime a rank over $Fbar_p$ with signed flags, the same pair laws, scale, lift, independent sum and repetition identities for the flags, and reduction of all rational subspaces. This reduction preserves ranks, inclusions and direct sums, commutes with the group action, and has the image inclusion and loss estimate of #xr("specialization").
]

#proof[
  Use #xr("arith-transport") on positive labels to reach all finite uniform alphabets. Apply #xr("signed-product") and #xr("signed-stable") and complete the union of the generated rational lattices. Every finite question has a common block, so the formula for the independent product holds on the required disjoint supports and density is by construction.

  For the local parts use #xr("local-CAT"), #xr("scalar-lattice"), #xr("comparison-cuts") and #xr("rays"). The proofs of these statements and #xr("ordered-index") apply to signed labels. They use the dilation, independent context and matrix laws on finite blocks and the availability of arbitrarily many independent copies in #xr("pair-exact"). All of these were verified above. A permutation transports the full formulas at every floor, hence the profiles, their translations and their pairings. At the residue places use #xr("residue-symmetries") and #xr("residue-cone"). The equality on generating cuts is their definition. The estimate on images follows from $iota_1<=iota$ and compatibility with normalized base change.
]

#source[For the starting hypotheses compare project 11, #raw("M17294.v827334") and #raw("w016441"). The scalar matrix laws at the primes are #raw("M64137.w988133"). Uniform fair-bit block permutations suffice for positive dyadic samples by #xr("matching"), using powers of two for common refinements. Invariance of image ranks then gives invariance of all linear questions by #xr("eliminate"). The independent sum in the input supplies the forgetting identity by #xr("forced-sum"). This explains the translation of the hypotheses. The output is the content of #raw("M35644.w058570") and #raw("M32461.v746865") on supported flags. Values on unsupported labels, if required as total functions, can be assigned zero. Compare #raw("M35659.w912216") for the stabilization. The bracket is #raw("M69642.w464261"). In the zeros project the extra pure sum condition #raw("M04735.w230002") is #xr("pair-reduction"), the pairing inequality #raw("M04735.w062931") is #xr("band-pairing"), and #raw("M22030.w347031") is the Frobenius identity of #xr("residue-symmetries").]

The assembly theorem has an existence hypothesis. It does not derive the initial adelic entropy bound from the axioms of a Markov category. A degree *of rational subspaces*, as distinct from the filtered image degrees and the local lattice degrees, is also still to be constructed.

#problems[
#exercise([A trivial action on a line])[
  Show that a unary rational subspace fixed by every finite block permutation has rank zero or one. Approximate it by a finite-block question and exchange that block with an independent copy. Deduce that an invariant filtration is scalar.
]

#exercise([Thin bands])[
  For an arbitrary finite $Y$, show that the right side of #xr("band-pairing") is nonincreasing in the width $a$ even above the largest gap. Why can it then fall below the middle term?
]

#exercise([Contact at the generating flags])[
  Prove that $beta_(F_x) (L(u F_y))=u ⟨F_x,F_y⟩$ for all $u>=0$ and signed observation flags $x,y$. Give a proof directly from #xr("pair-exact") and another by approximating with finite flags.
]
]
