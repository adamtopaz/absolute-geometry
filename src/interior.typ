#import "style.typ": *

= Interpolating two subspaces <ch-interior>

#intro[If a line of subspaces were given by scalar linear inequalities, a point between two labels would satisfy every inequality satisfied at the ends. Subspaces measured modulo a third subspace present a difficulty. Two representatives can agree in the quotient without agreeing in the original space. We shall bound the resulting error by an integrable function of the depth of the quotient.]

== Translations and convexity <sec-label-translation>

Take a Euclidean family in the sense of #xr("euclidean-labels") with the realization of #xr("relative-representation"). Write $a=(xi,c)$ for a label, and abbreviate a height change $(xi,c+u)$ to $a+u$ for a real scalar $u$. Addition and subtraction of labels are vector operations in $E times RR$. The source and target subspaces are $S(a)$ and $K(a)$. For a nonempty finite list of targets $d_l$ write
$ B=⋂_l K(d_l), quad A_B (a)=S(a) or B. $
We shall call such a $B$ a bottom. Any finite sum of sources has finite size over it.

#prop([Translation of all labels],key:"label-translation")[
  Adding a common label $h$ to every source and every target leaves every matrix rank unchanged.
]

#proof[
  The rank of a matrix is bounded above by the sum of its single-entry ranks. Use a diagonal matrix with these entries, repeating each input and adding the outputs with the same row index. Both operations respect labels. Each scalar rank is unchanged under the common translation by $t h$ for real $t$, since it uses only differences. The logarithm of rank of a fixed nonzero matrix is convex on this entire line and bounded above, hence constant.
]

In particular #xr("bounded-size") transports bounded subspace calculations under these translations, including intersections and limits. We will need both this invariance and the scaling under separate changes of input and output heights.

#lem([A segment of labels],key:"convex-labels")[
  If $a=s a_0+t a_1$ with $s,t>=0$ and $s+t=1$, then
  $ S(a)&<=S(a_0) or S(a_1) or B, \
    H and K(a_0) and K(a_1)&<=K(a) $
  for every bottom $B$ and every finite join $H$ of sources.
]

#proof[
  Take three source columns with all entries one, with rows repeated for the targets of $B$. The rank measures $S(a_0) or S(a_1) or S(z)$ over $B$. At $z=a_0,a_1$ it is the size of the first two alone. Convexity of its logarithm and monotonicity imply equality at $a$. Strictness gives the first assertion. Use #xr("dual-rank") for the second.
]

For a bottom $B$ and a bounded family of sources the spaces $A_B (a)$ vary continuously in rank distance as $a$ varies. Indeed sizes of sums of two such spaces are ranks of two columns of ones. These are continuous by finiteness and convexity of the logarithm, and the distance follows by modularity. The dual assertion holds for a target intersected with a finite sum of sources.

== The interpolation error <sec-interpolation-loss>

Fix $a=s a_0+t a_1$ and $B=⋂_l K(d_l)$ as above. Use $P(u)=S(a+u)$ and $P_i (u)=S(a_i+u)$ for $i=0,1$. Use the translated bottoms
$ Q(u)=⋂_l K(d_l+u), quad
   Q_i (u)=⋂_l K(d_l+(a_i-a)+u). $
Set $v=r(P(0),Q(0))$ and $v_(i k)=r(P_i (0),Q_k (0))$. By #xr("label-translation") and #xr("relative-shifts"),
$ r(P_i (u),Q_k (w))=v_(i k) exp(u-w), quad v_(0 0)=v_(1 1)=v. $
For $R>=0$ define a deeper bottom and a loss
$ B_R &=Q(-R) and Q_0 (-R) and Q_1 (-R), \
  sigma(R)&=r(A_(B_R) (a_0) and A_(B_R) (a_1), A_B (a)). $
The loss is decreasing and bounded by $r(S(a_0),B)$. It counts how much of the intersection at the deeper bottom still falls outside the intermediate space at the original bottom.

#thm([Integrated interpolation error],key:"integrated-error")[
  We have
  $ integral_0^infinity sigma(R) dif R <= v_(0 1)+v_(1 0). $
  In particular $sigma(R)<= (v_(0 1)+v_(1 0)) slash R$ for $R>0$, and $R sigma(R)->0$ as $R->infinity$.
]

We will compare two lists of pairs of subspaces. We use the order and lattice operations on pairs componentwise.

#lem([Sorting in a modular lattice],key:"sort-pairs")[
  In a finite-size interval take increasing lists $X_i,Y_j$ of pairs, of lengths $p,q$ starting at index zero. Use the bottom pair at index $-1$ and the top pair at indices $p,q$. For $0<=m<p+q$ put
  $ Z_m=⋁_(i+j=m) (X_i and Y_j)
       =⋀_(i+j=m-1) (X_i or Y_j). $
  Use indices from zero to the terminal indices in the first formula and from $-1$ to the last actual indices in the second. For a pair $X=(U,V)$ write $r(X)=r(U,V)$. Then
  $ sum_m r(Z_m)<=sum_i r(X_i)+sum_j r(Y_j), $
  with no added endpoints counted.
]

#proof[
  Replacing two pairs by their meet and join cannot increase the sum. Indeed $r(U,V)=dim U-dim(U and V)$ in this interval. The intersection operation preserves componentwise meets and sends the componentwise join above the join of the two intersections. Apply modularity of dimension.

  Two finite chains in a modular lattice generate a distributive lattice by the proof of #xr("integral-grid"). That argument uses only modularity and the inclusions along the two chains. It applies also to pairs. Sort the combined list by any sequence of comparisons that sorts ordinary lists, for example successive insertion. In the finite distributive lattice it suffices to check the result for zeros and ones by the lower-set representation in #xr("entropy-psd"). If the lists begin with $u,v$ zeros respectively, the first expression is one exactly when $u+v<=m$. The second is zero exactly when $u+v>=m+1$. These are the entries of the sorted list. This proves both descriptions and the inequality.
]
== Proof of the bound <sec-integrate-error>

#proof(what:[Proof of #xr("integrated-error")])[
  If $s t=0$ the loss vanishes. Assume both coefficients are positive. Fix a distance $R>0$. Choose a positive integer $n$ and write
  $ p=ceil(s n), quad q=ceil(t n), quad N=p+q, quad eta=R slash N. $
  Use two meshes with points
  $ u_i=i eta slash s quad (0<=i<=p), quad
    w_j=j eta slash t quad (0<=j<=q). $
  Set $U=u_p$, $W=w_q$. As $n -> infinity$, both last points converge to $R$. The reason for different mesh sizes is the identity $s u_i+t w_j=(i+j)eta$.

  *The two lists.* Work in the interval with bottom $B_eta$ and top
  $ T=P_0 (U) or P_1 (W) or B_eta. $
  Its size is finite. Take the following pairs, with $0<=i<p$ and $0<=j<q$.
  $ X_i &= (P_0 (u_i) or P_1 (0) or B_eta,
          T and Q_0 (u_i-eta) and Q_1 (W-eta)), \
    Y_j &= (P_0 (0) or P_1 (w_j) or B_eta,
          T and Q_0 (U-eta) and Q_1 (w_j-eta)). $
  In each pair one label moves and the other contributes its lowest source and highest target. These end terms will ensure that both sorting formulas work even at the boundary.

  By subadditivity over joins in the first argument and meets in the second,
  $ e^(-eta) r(X_i)
        &<=v+v_(0 1) e^(u_i-W)+v_(1 0) e^(-u_i)+v e^(-W), \
    e^(-eta) r(Y_j)
        &<=v+v_(1 0) e^(w_j-U)+v_(0 1) e^(-w_j)+v e^(-U). $
  Indeed $B_eta$ contributes nothing and both sources already lie in $T$. Subadditivity follows by splitting through one of the two spaces and using contraction of a join or meet.

  *After sorting.* Write $Z_m=(C_m,D_m)$ as in #xr("sort-pairs"). For $1<=m<N$ let $h=(m-1)eta$. Then
  $ C_m &>= P(h) or ((P_0 (h) or B_eta) and (P_1 (h) or B_eta)), \
    D_m &<= Q(h). $

  For the first assertion use the meet of joins indexed by $i+j=m-1$. In each interior join the weighted average of $a_0+u_i$ and $a_1+w_j$ is $a+h$. Apply #xr("convex-labels") with bottom $B_eta$ to include $P(h)$. Also at least one height is at least $h$, so the join contains the displayed intersection. At the boundary a single $X_m$ has heights $u_m,0$ with average $m eta>=h$, and a single $Y_m$ has the corresponding property. This proves the lower bound for $C_m$.

  For $D_m$ use the join of meets indexed by $i+j=m$. Each term lies in
  $ T and Q_0 (u_i-eta) and Q_1 (w_j-eta). $
  This includes the boundary $i=p$ or $j=q$ because of the highest targets in the lists. The weighted average of the target labels for each $l$ is $d_l+h$. Apply the dual half of #xr("convex-labels") on $P_0 (U) or P_1 (W)$. We may include $B_eta$ in this join as well, since it lies in both test spaces and in $Q(h)$, and the modular identity then applies.

  *Accounting for the excess.* The baseline $r(P(h),Q(h))$ is $v$. By nested additivity, the lower bound for $r(Z_m)$ is at least $v$ plus
  $ r((P_0 (h) or B_eta) and (P_1 (h) or B_eta),P(h) or Q(h)). $
  This last expression is $sigma(m eta)$. Indeed lower all heights by $h$. The old bottom $B_eta$ becomes $B_(m eta)$. To justify the shift even though $Q(h)$ can have infinite size over $B_eta$, compute the last difference using the first space and its intersection with $P(h) or Q(h)$. Both are bounded presentations over $B_eta$. Membership in the second argument requires a variable in $P(h)$ with difference in all the targets of $Q(h)$. This is well defined modulo $B_eta<=Q(h)$. Apply #xr("relative-shifts").

  *Passing to integrals.* Sum over $1<=m<N$, discard the nonnegative size at zero and use #xr("sort-pairs"). Multiply by $eta$. On the left, the lower bound tends to
  $ R v+ integral_0^R sigma(h) dif h. $
  The function is bounded monotone, so its Riemann sums converge. On the right, the $X$ list gives $s$ times the integral over $[0,R]$ of
  $ v+v_(0 1) e^(u-R)+v_(1 0) e^(-u)+v e^(-R). $
  The $Y$ list gives $t$ times the same integral with the cross coefficients exchanged. In both cases the two nonconstant exponentials integrate to $1-e^(-R)$. Canceling $R v$ gives
  $ integral_0^R sigma(h) dif h
       <=(v_(0 1)+v_(1 0))(1-e^(-R))+R v e^(-R). $
  Let $R$ tend to infinity. The pointwise estimate follows from monotonicity, and the stronger limit from $R sigma(R)<=2 integral_(R slash 2)^R sigma(h) dif h$.
]

#cor([Simultaneous interpolation],key:"deep-interpolation")[
  Given finitely many segments of labels, one intermediate point on each, a bottom $B$ and $epsilon>0$, there is a bottom $B'<=B$ such that
  $ r(A_(B') (a_0) and A_(B') (a_1),A_B (a))<epsilon $
  for every one of the segments with its specified point.
]

#proof[
  Take a sufficiently deep bottom in #xr("integrated-error") for each test and use their intersection. Decreasing the first argument preserves the inequalities.
]

#source[The qualitative interpolation statement is used in Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=99")[_An arithmetic system of measured subspaces_], Lemma 5.12. Here #xr("label-translation") permits any finite meet of target conditions in the two lists. Keeping the lowest sources and highest targets throughout the sort gives the integrated bound.]

#problems[
#exercise([One target])[
  With $B=K(d)$ and $h_i=a_i-a$, express $v_(0 1)+v_(1 0)$ using the scalar law. Show that for fixed vector differences its ratio to $v$ grows at most exponentially in the absolute height difference between $a_0$ and $a_1$.
]
#exercise([The dual error])[
  State #xr("integrated-error") for two targets tested on a finite sum of sources. Write out the three sums of sources which determine the growing top, checking the signs of the heights.
]
]
