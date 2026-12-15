#import "style.typ": *

= A rank with two lists of labels <ch-tagged>

#intro[The strip for a pair of flags will be the entry of a matrix construction. We let the input column decide which observations to make on the lower side and the output row decide which to make on the upper side. The coefficients of the matrix matter. For example, row operations are allowed only when they respect the prescribed observations. The result is a rank with both source and target conditions.]

== Matrix ranks with labels <sec-two-labels>

#defn([Two lists of labels],key:"two-rank")[
  Let $C,D$ be preordered sets. To a matrix $T$ over a field with column labels $a=(a_i)$ in $C$ and row labels $d=(d_r)$ in $D$, assign a finite number $N_d^a (T)>=0$. Call this a rank with labels if it vanishes on zero and has the following properties.

  + For column and row substitutions,
    $ N_d^(a') (T Q)<=N_d^a (T) quad &"if" quad Q_(i j)!=0 ==> a'_j<=a_i, \
      N_(d')^a (P T)<=N_d^a (T) quad &"if" quad P_(s r)!=0 ==> d_r<=d'_s. $
  + A block diagonal matrix has rank the sum of the ranks of its diagonal blocks, with labels inherited from the whole matrix.
  + The rank can only increase on inserting an upper right block in a block diagonal matrix.
]

Think of an increasing family $S(a)$ of allowed inputs and an increasing family $K(d)$ of negligible outputs. The rank should count the dimension of the image of $product_i S(a_i)$ modulo $product_r K(d_r)$. Each of the rules is necessary in this interpretation. Later we shall prove sufficiency, allowing a dimension that is real on finite intervals.

For the moment the two sets of labels are the same. A label $(x,c)$ consists of a positive observation flag and a real height. Here positive refers to the parameter of the observation flag and includes the zero flag. Put
$ (x,c)<=(x',c') quad "if and only if" quad x=x' " and " c<=c'. $
All flags in a given matrix are on a common experiment. Use $a_i=(x_i,gamma_i)$ on the columns and $d_r=(y_r,f_r)$ on the rows.

== A tensor for a linear map <sec-strip-matrix>

Fix a spectral plane, a width $L>0$ and a finite set $E$ of positive levels containing all the breaks of the flags. With the conventions of #xr("ch-samples"), repeat the following entry for every list $u in Omega$ and pair of indices $r,i$, using coefficient $T_(r i)$.
#align(center)[#table(
  columns:(auto,auto,auto),stroke:none,inset:(x:8pt,y:3.5pt),
  table.hline(stroke:0.6pt+rule),
  [*Position*],[*Letter*],[*Score*],
  table.hline(stroke:0.45pt+rule),
  [$(0,0)$],[$(i,u)$],[$gamma_i-c_j (x_i)$],
  [$(0,L)$],[$(r,u)$],[$-f_r-c_j (y_r)$],
  [$(b_j t,0)$],[$(i,[u]_(x_i (t)))$],[$0$],
  [$(b_j t,L)$],[$(r,[u]_(y_r (t)))$],[$0$],
  table.hline(stroke:0.6pt+rule),
)]
In the table $c_j (x)$ denotes the correction of #xr("flag-correction"). There is one leg on each side for every $t in E$. The symbols on different legs need not come from a common alphabet. Denote this tensor with scores by $B_(j,L) (T;a,d)$, writing $Phi_w (B)$ for its value. When the upper flags are zero we can dispense with their auxiliary legs, as we will see below.

For $T!=0$ form the normalized value
$ Z_(j,L) (T;a,d)=Phi_w (B_(j,L) (T;a,d))-L log abs(Omega). $
The contribution from a single nonzero entry in isolation is exactly
$ z_(r i)=gamma_i-f_r + D_(j,L) (x_i,y_r). $
A nonzero rational coefficient does not affect this formula. Since projection to any pair of indices is allowed, #xr("weighted-entropy") gives
$ max_(T_(r i)!=0) z_(r i) <= Z_(j,L)
     <= max_(T_(r i)!=0) z_(r i) + G_j log card(supp T), $
where $G_j$ is the half perimeter of all the positions. In particular $L<=G_j<=L+O(b_j)$.

#defn([The rank of the strip],key:"strip-rank")[
  Fix once and for all a free ultrafilter $cal(U)$ on the positive integers. Use the same one on all samples and all matrices. Put
  $ N_(L,d)^a (T)=lim_(j -> cal(U)) exp(Z_(j,L) (T;a,d) slash L) quad (T!=0), $
  and set the rank of zero equal to zero. Write $N_d^a$ when $L=1$.
]

Here the ultralimit of a bounded real sequence is the unique point of a compact interval containing the sequence for which every neighborhood contains the terms on a set in $cal(U)$. Existence follows by compactness and uniqueness by separation. Ordinary limits agree with these limits and continuous operations commute with them. Boundedness above and below of $Z_(j,L)$ follows from #xr("strip-bounds"). Thus every nonzero matrix has strictly positive rank. We need no uniqueness assertion as the ultrafilter varies.

#lem([Moving a matrix index],key:"move-matrix-index")[
  For fixed data the following changes in the array affect the weighted value by at most $O(b_j)$.
  + Pass to another finite set of levels containing all the breaks.
  + At an auxiliary leg retain only the name of the flag in place of the index. If the flag there is fixed, retain just the reading.
  + Use a separate auxiliary leg for each possible flag at that end, giving each inactive leg a single blank letter.
]

#proof[
  Sending an endpoint index to a fixed finite list of sites at distance $O(b_j)$ costs $O(b_j)$ by #xr("weighted-entropy"). The size of the list alphabet $Omega$ does not enter this cost. Thus we can restore the endpoint indices at will. Once supplied, they permit splitting or regrouping the auxiliary legs at the same position. For a new level the endpoint and an existing farther reading know its class list if nonconstant. Copy on their segment. In the constant case only the endpoint index is needed. Erasing unneeded readings is a restriction. These operations leave the endpoint scores intact.
]

== The rank laws <sec-strip-rank-laws>

#thm([The strip gives a rank],key:"strip-laws")[
  For every $L>0$ the numbers of #xr("strip-rank") give a rank with labels over $QQ$. They are preserved under refinement of experiments. Increasing all column heights by $u$ and all row heights by $v$ multiplies the rank by $exp((u-v) slash L)$. At the same flag $x$ one has
  $ N_(L,(x,f))^((x,c)) (1)=exp((c-f) slash L). $
  If the plane is homogeneous, division of all flag levels and heights by $L$ reduces the rank to width one.
]

#proof[
  Apply #xr("round-lists") for refinement, and #xr("move-matrix-index") for independence of the choice of levels. For a column substitution first retain only the flag names and readings at auxiliary legs. Apply the matrix $Q$ at the lower endpoint, sending $(i,u)$ to the sum of $(j,u)$ with coefficients $Q_(i j)$. Nonzero entries mix identical flags, so the other letters remain correct. The new score is at most the old, since $gamma'_j<=gamma_i$ on these pairs and the corrections agree. Restore indices and take the limit using #xr("weighted-rules"). The row operation uses the opposite inequality on heights since their signs are negative.

  For a diagonal sum with nonzero parts, both endpoints can read the block. The two bounds in #xr("weighted-entropy") use the same list of values and the two scales $L,G_j$. They differ by at most $(G_j-L)log k$ for $k$ blocks, by the entropy formula. Subtract the common normalization. On exponentiating at scale $L$ we obtain addition in the limit. Unused zero blocks contribute nothing, since padded alphabets can be removed. The first-coefficient rule applied to the endpoint block numbers erases the upper right block without increasing the value, exactly as in #xr("sec-type-rules").

  Translation of heights changes the total score by the constant $u-v$. The scalar calculation is #xr("trapezoid-formula"). For the last assertion divide the positions by $L$ and use homogeneity of the weighted value and linear scaling of the corrections.
]
== Changing the coefficient matrix <sec-matrix-products>

For a pair of labels on independent samples write
$ (x,c) ⊕ (x',c')=(x ⊕ x',c+c') $
using #xr("flag-energy"). Apply this notation to all pairs of entries of two lists, indexed by the Cartesian product.

#thm([Independent multiplication],key:"strip-product")[
  For two labeled matrices on independent samples, their Kronecker product satisfies
  $ N_(L,d ⊕ d')^(a ⊕ a') (T tensor T')
     =N_(L,d)^a (T) N_(L,d')^(a') (T'). $
  In particular a common independent flag can be appended to every label on both lists without changing rank.
]

#proof[
  The zero case is immediate. Choose the same set of levels for all the flags. Apply #xr("independent-lists") and split all letters at the same site into their two constituents. The coefficient on the new array is the product of the old coefficients. Up to an error tending to zero in the scores, this is exactly the tensor product on the separate list sets. Both the weighted value and the logarithmic normalization add. Exponentiate, then take the common ultralimit. For the last assertion use the scalar $1$ with the appended flag at both ends and heights zero.
]

#prop([Constant flags on each side],key:"same-side-flags")[
  Suppose every column has flag $x$ and every row has flag $y$, with arbitrary heights. Use #xr("weighted-minors") on $T!=0$ with row scores $-f_r$ and column scores $gamma_i$, writing $h_k$ for its successive weights. Then
  $ N_(L,d)^a (T)=
   exp(lim_(j -> cal(U)) D_(j,L) (x,y) slash L)
   sum_(k=1)^(rankop T) exp(h_k slash L). $
]

#proof[
  Suppress all auxiliary copies of the indices by #xr("move-matrix-index"). The tensor factors as the matrix at the two endpoints times the strip for the two flags. The corrections belong to the strip. Use the exact product law and the formula for minors.
]

In particular with all flags equal and all heights zero, the answer is ordinary matrix rank. If two unrelated flags are used at constant heights, #xr("strip-bounds") bounds the extra factor separately from the matrix calculation.

#ex([A one-sided test])[
  For columns $(x_i,beta_i)$ and plain rows $(0,0)$, let $m>0$ be the number of rows of a nonzero integer matrix $V$. The expression
  $ m (Phi_w (B_(j,L))-L(log m+log abs(Omega))) $
  has ultralimit
  $ m L log frac(N_(L,d)^a (V),m). $
  When the column flags are all zero and $V$ has full row rank, #xr("same-side-flags") and expansion at large $L$ give the sum of the $h_k$. This is the maximum weight of a basis of columns. For general flags our aim is to identify the limit with the degree $J$ of #xr("J").
]

#source[For the one-sided array compare project 11, #raw("P/M53265.lean"), #raw("w315550"), #raw("w158275"), #raw("w420562"), #raw("w219733") and #raw("w926334"). Its two endpoint indices use a disjoint union and its class names are sets, including singletons for the full list. These choices are equivalent by reindexing and removing unused letters. See also #raw("P/M36728.lean") on disjoint blocks and Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=96")[_An arithmetic system of measured subspaces_], Construction 5.9, for the two lists of labels.]

#problems[
#exercise([A rank of a scalar])[
  Put the flag of a fair bit on the column and a zero flag on the row, both at height zero. Find the width-one rank of $1$. What changes if a second independent bit replaces the zero flag?
]
#exercise([A constraint on the logarithm])[
  For a fixed nonzero matrix show that its logarithmic rank is convex in the heights and is Lipschitz for the sum of the two supremum norms, with constant $1 slash L$. Determine the signs and the sums of the row and column coordinates of any supporting vector.
]
]
