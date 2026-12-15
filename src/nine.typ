#import "style.typ": *
#let osc=math.op("osc")

= Nine arithmetic estimates <ch-nine>

#intro[We collect the results of the last three parts. Several estimates concern the same integer matrix, viewed first through its kernel, then through the change of its rank at a prime, then through its real size. The table gives the precise correspondence with the arithmetic source. It is also a guide to which hypotheses enter each estimate.]

== A single choice of degree <sec-nine>

Begin with an arithmetic rank on fair bits satisfying the Gaussian calibration on common chains, as in #xr("comparison-data"). Use the comparison constructed there, and the *same* height of #xr("global-height") throughout. A finite question means a finite rational linear construction from the signed observation cuts. A finite flag here has finitely many weights and all its cuts are finite questions. The integral models and the reduction at $p$ use pure representatives.

#thm([The nine estimates],key:"nine-results")[
  With these hypotheses the degree $-h$ and its induced flag heights satisfy simultaneously the following assertions with the common upper constant $C=2000$ in the bounds of project 11.
]

#block(breakable:false)[
  #set text(size:9.3pt)
  #table(columns:(1fr,auto,auto),inset:(x:3pt,y:4.2pt),stroke:none,
    table.hline(stroke:0.65pt+green),
    [*Estimate*],[*Statement*],[*In this book*],
    table.hline(stroke:0.4pt+green),
    [Rounding a signed observation],[#raw("w461594")],[#xr("cost-gaussian")],
    [Adding two finite flags],[#raw("w292158")],[#xr("height-merge")],
    [Independent local modifications],[#raw("w107430")],[#xr("block-archive")],
    [Height in an ordinary fiber],[#raw("w279483")],[#xr("ordinary-height")],
    [Contact, with real refinement],[#raw("w801447")],[#xr("uniform-balance")],
    [Good reduction and slope jumps],[#raw("w908431")],[#xr("slope-jump"), #xr("ordinary-good")],
    [Specialization at a mark],[#raw("w666657")],[#xr("marked-cost")],
    [Variation near zero],[#raw("w002778")],[#xr("nearby")],
    [Four marked points],[#raw("w246758")],[#xr("four-points")],
    table.hline(stroke:0.65pt+green))
]
The middle column refers to the definitions in #raw("M69642.lean") of project 11. They are the nine components of #raw("w339979") after nonnegativity of the constant.

#proof[
  The sign of the degree is fixed by the identity $D_nu (X)=-F_nu (X)$ of #xr("sec-model-arity"). In particular the left side of the independent modification estimate is $F_nu$. The local contact used in adding flags is $C_p$ in #xr("ch-merge"). Indeed at any threshold there are only finitely many distinct intersections of cuts. Their full integral sum occurs among the finite sums in the infimum in the source, and every smaller sum has at least as large a deficiency.

  For the first estimate, the rounding rule agrees at all thresholds including grid points, and the clipping is performed last. Use $4 sqrt(pi)<=8$ and $log 2<1$. For the second, both oscillations are at most $2R$ and $log(2R slash delta)>=log 2$ for the common mesh $0<delta<=R$. The third is precisely the final bound of #xr("block-archive"). Fixing the projection to one block includes the exchanges outside it used there. A common conjugation is allowed.

  The next five estimates use frames integral of determinant one. A frame bound $H$ is a bound on the absolute value of every entry. With no marks one may use $H=1$ because the section spaces are full and all the asserted costs vanish. In the fourth estimate discard the positive index and use the smaller constant $16$. In the fifth, the two conventions of #xr("sec-disjoint-contact") give the two lower estimates, with $eta_(v_0)=0$ in the second. The other estimate concerns each individual bracket. The constant $28$ suffices for all three.

  In the sixth and seventh take $delta_p$ of #xr("sec-line-good") and $epsilon_p (P)$ of #xr("marked-cost") respectively. Compatibility of the specified residue data in the source requires exactly the reduced frames, reduced flags and same radii on a line with distinct marks. Only the summability bounds are required at the remaining primes. The two constants are at most $104$. In the eighth take $tau_p$ of #xr("nearby") and use $osc(Z)<=2R'$ on the indicated interval. The summability bounds in each case imply the assertions for arbitrary finite sets of primes by nonnegativity.

  Finally the four-point comparison needs only the first rows of the frames, since the conditions are unchanged under a change of the complementary row. The error in #xr("four-points") is at most $6S^2 log c+60m^2 log(2m)$, covered by $9S^2 log c+2000m^3 log(2m)$. The estimates hold together because none of the constructions in this proof requires a new choice of height.
]

== What the estimates measure <sec-nine-use>

There are three distinct uses of a place in these results.

+ As an integral model, a place contributes the index of the image of an integral matrix in its saturation. This is a length, and a whole sum of such lengths is controlled by the real sizes of the rows.
+ As a special fiber, the place detects new sections. The immediate defect is the deficiency at precision one. Higher powers enter as soon as we compare sections at two nearby points.
+ As a direction of approach to a mark, it contributes a Busemann value. The value uses the valuation of an integer as a length of travel. At the real place, the corresponding restriction of a Laurent row records the alignment of the output with the successive coefficient spaces.

These three uses meet in #xr("contact-index"), #xr("near-cut") and #xr("four-finite"). They explain why a theory retaining only the ranks over the residue fields would have difficulty with repeated prime factors. They also identify precisely where the simultaneous adelic bound of #xr("arith-rank") is used. The construction of $h$ uses this hypothesis once. The arguments on the marked line then work with kernels, indices, quantitative bounds on integer matrices and the geometry of filtrations.

#source[Compare the assembly #raw("M61322.w196616") of project 11. That result is stated for the degree structure of the archive. The argument here proves the required estimates for the degree constructed in this book. The existence of the initial arithmetic rank and the subsequent deduction of global estimates on Witt jets and prime sums are separate mathematical questions.]

#problems[
#exercise([One model for several computations])[
  For fixed integral data on a line and a finite list of rational points, exhibit one summable family of local errors controlling all the good reduction comparisons and the comparisons at the listed points, including the marked ones.
]

#exercise([Where the prime powers enter])[
  In #xr("near-cut") suppose the nearby parameter is divisible by $p^t$ and the new condition has width $n$. Identify the two different uses of the product $n t$. Which estimates in the table still have meaning if one retains only precision one?
]
]
