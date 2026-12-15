#import "style.typ": *

= Real weights and rational maps <ch-weighted>

#intro[Assign a real box at infinity and a pure lattice at every finite prime to a rational subspace. When one coordinate is multiplied by a rational number, its real radius changes. The index chain rule tells us how to adjust the degree. The construction in this chapter enforces this balance before asking for additivity.]

== The extremum over all directions <sec-weighted-extremum>

Write $X=(S,a)$ for a finite subspace $S$ in $m$ coordinates with weights $a_1,dots,a_m$. Its real radii are $exp(-a_i)$. Write $s(a)=sum_i a_i$, with signs retained. Use $X ⊕ Y$ for direct sum with concatenation of the weights, and $X^n$ for $n$ copies by direct sum.

#defn([An extremum for a weighted subspace],key:"weighted-gain")[
  Let $Psi(S,a)$ be the supremum of
  $ Delta(S ⊕ D;V)+s(a)+s(b)-H(D,b) $
  over auxiliary boxes of generating cuts $D$ with arbitrary weights $b$ and ordered rational lists $V$ complete for $S ⊕ D$ and admissible for $(a,b)$ in the sense of #xr("sec-rational-row"). Call these data a test for $X$. The auxiliary box and the list may be empty when the completeness condition permits it.
]

There is always a test with a finite value. Take no auxiliary box and use the standard directions individually scaled by sufficiently small positive rationals. The only possible infinite value of the supremum is therefore positive infinity.

#prop([Elementary bounds],key:"weighted-elementary")[
  The function is invariant under simultaneous permutation of coordinates and weights and under the sample group. For $X=(S,a)$ and a box $D$,
  $ Psi(S,0)>=0, quad Psi(D,b)<=H(D,b), $
  $ Psi(X)+Psi(Y)<=Psi(X ⊕ Y), $
  $ Psi(X ⊕ (D,b))<=Psi(X)+H(D,b). $
]

#proof[
  Invariance follows by transporting tests. For the first inequality use standard unit columns, whose successive indices are nonnegative. The box bound follows by applying #xr("rational-box") to the combined box and subtracting the auxiliary term. Concatenating two disjoint lists proves superadditivity by additivity of indices in disjoint coordinate blocks. The last inequality follows by treating $D$ as an additional auxiliary box.
]

#lem([A change of units],key:"weighted-units")[
  Let $d$ be a diagonal matrix with entries $d_i in QQ^times$ and put $c_i=log abs(d_i)$. In any additional weighted direct summand $Z$ one has
  $ Psi((d S,a-c) ⊕ Z)=Psi((S,a) ⊕ Z)-I(d,S). $
  Whenever the values are finite, adding a common real $t$ just on the $S$-coordinates gives
  $ Psi((S,a+t) ⊕ Z)=Psi((S,a) ⊕ Z)+t r(S). $
]

#proof[
  Multiply the corresponding rows of every test by $d$. The new lists satisfy exactly the transformed radius inequalities. The inverse transformation gives a bijection of the tests. In #xr("direction-frame") the logarithm of the determinant is $s(c)$, canceled by the change of $s(a)$. The remaining correction is $-I(d,S)$ by the direct sum formula.

  For $exp(-t)$ rational take this value on the diagonal and use the multiplier rule on $S$. For general $t$ note that the supremum less $s(a)$ is nonincreasing in each weight of $a$, by inclusion of the sets of admissible lists. Squeeze between the formulas for two nearby log-rational shifts. The same argument gives finiteness at every common shift if the starting value is finite.
]

== Two ways of separating the variables <sec-weighted-ops>

For a rational matrix $g$ from $m$ to $n$ coordinates define
$ L(g;a,b)=sum_(j=1)^n log (1+sum_(i=1)^m abs(g_(j i)) exp(b_j-a_i)). $
This quantity is measured on the real boxes. It is the logarithm of the product of the ratios of the enlarged radii to the original target radii when we add the image of the source box and take the smallest coordinate box containing the result.

#thm([Kernel and image bounds],key:"weighted-ops")[
  For a coordinate projection $pi$ retaining the $x$-coordinates and omitting the $y$-coordinates put $Q=pi S$, $K=braces(y:(0,y) in S)$. Write $a=(a_x,a_y)$. Then
  $ Psi(S,a)>=Psi(K,a_y)+Psi(Q,a_x)+I(pi,S). $
  For any rational matrix $g$ and any target weights $b$, put $K_g=S sect kerop g$. Then
  $ Psi(S,a)>=Psi(K_g,a)+Psi(g S,b)+I(g,S)-L(g;a,b). $
]

#proof[
  *A coordinate projection.* Choose a test on each of $K,Q$. Append both auxiliary boxes to $S$ with their prescribed weights. Include the first auxiliary box in the coordinates to be omitted and the second in those to be retained. The coordinate kernel and image of this enlarged projection are the two initial spaces of the tests. The index is still $I(pi,S)$ because the auxiliary maps are zero and identity on their respective boxes. Concatenate the lists by #xr("glue-lists"). Their row radii are unchanged, and the weight and auxiliary terms add. Take suprema.

  *A general map.* First work on the graph $G=f S$, with $f x=(x,g x)$, given the weights $(a,b)$. Project to the target coordinates by $pi_y$. The preceding construction starts from tests on $(K_g,a)$ and $(g S,b)$. We describe how to turn its resulting graph test into one for $(S,a)$.

  Apply the inverse shear
  $ U(x,y)=(x,y-g x) $
  to the graph and to the columns, acting as the identity on auxiliary coordinates. The initial subspace becomes $S ⊕ 0$ with the same auxiliaries. The shear has determinant one. By #xr("direction-frame") its change in $Delta$ is $-I(U,G)=I(f,S)$, since $U f$ is the standard inclusion. Together with the projection contribution the change is
  $ I(f,S)+I(pi_y,G)=I(g,S). $
  Indeed the correction in #xr("index-rational") is $I(f,K_g)=0$.

  Each target row of the new list has absolute row sum at most
  $ exp(-b_j)+sum_i abs(g_(j i))exp(-a_i)=exp(-b'_j), $
  defining $b'_j$. This is the triangle inequality for the row sum under the shear. The other rows retain their bounds. Use the zero subspace in the target rows as an extra auxiliary box at weights $b'$. Its $H$ is zero. The change of the weight sum is $s(b')-s(b)=-L(g;a,b)$. Thus the new score is the sum of the original two scores plus $I(g,S)-L(g;a,b)$. Taking the two suprema proves the theorem.
]

#cor([Finiteness from a presentation],key:"weighted-finite")[
  For $S=M(D sect kerop N)$ with $M,N$ integral, put $A=mat(Id;N;M)$. Then
  $ 0<=Psi(S,0)<=H(D)+L(A;0,0). $
  The same upper bound multiplied by $n$ holds for $n$ parallel copies. All values $Psi(S,a)$ are finite.
]

#proof[
  Apply the second inequality of #xr("weighted-ops") to $A$ on $D$ with weights zero. Both its kernel term and the index are nonnegative. By the box estimate,
  $ Psi(A D,0)<=H(D)+L(A;0,0). $
  Project $A D$ to the $N$-coordinates and keep the coordinate kernel. Then project that kernel to the $M$-coordinates to get $S$. At each operation the unused piece has nonnegative extremum and the index is nonnegative, so the bound survives. Direct sums of the same presentation multiply the bound by $n$. Finally use #xr("weighted-units") on common shifts above and below all entries of $a$ and monotonicity after subtracting $s(a)$.
]

In the same way, for weights $a'=a+u$ on a fixed nonempty group of $m$ coordinates, the difference
$ B=Psi((S,a') ⊕ Z)-Psi((S,a) ⊕ Z) $
obeys
$ s(u)-(m-r(S))max_i u_i <= B <=s(u)-(m-r(S))min_i u_i. $
In particular the dependence on the weights is continuous, uniformly in the additional summand $Z$.

== A family of repeated projections <sec-regularized>

The function $Psi$ is superadditive. We need an estimate which allows the kernel and the image to be tested *together*, even in the presence of other summands. Define
$ Phi(X)=lim_(N arrow.r infinity) frac(Psi(X^N),N)
      =sup_(N>=1) frac(Psi(X^N),N). $

#lem([The repeated limit],key:"repeated-limit")[
  The displayed limit exists and is finite. It satisfies #xr("weighted-elementary") with $Phi$ in place of $Psi$ and has the same changes under #xr("weighted-units").
]

#proof[
  The sequence in the numerator is superadditive, bounded above linearly by #xr("weighted-finite") and the estimate for varying weights, and bounded below by $N Psi(X)$. For any fixed $l$ write $N=q l+r$ with $0<=r<l$. The quotient has lower limit at least $Psi(X^l) slash l$ by using $q$ blocks and bounding the remaining finitely many values below. Take the supremum over $l$. The rules follow by applying them to $N$ copies and dividing by $N$.
]

#thm([Testing the two pieces together],key:"contextual")[
  In the notation of #xr("weighted-ops") and for *every* additional weighted subspace $Z$,
  $ Phi((S,a) ⊕ Z)
    &>=Phi((K,a_y) ⊕ (Q,a_x) ⊕ Z)+I(pi,S), \
  Phi((S,a) ⊕ Z)
    &>=Phi((K_g,a) ⊕ (g S,b) ⊕ Z) \
    &quad + I(g,S)-L(g;a,b). $
]

#proof[
  Start with a projection. Use $n$ copies of $S$ and $Z$. Number the two sets of coordinates in copy $i$ by $x_i,y_i$, and write $Z_i$ for the extra group. Omit coordinates successively in the following groups,
  $ y_1, quad (x_1,y_2,Z_1), quad
        (x_2,y_3,Z_2), quad dots, quad
        (x_(n-1),y_n,Z_(n-1)), quad (x_n,Z_n). $
  For the first projection the coordinate kernel is $K$. For each middle projection it is $Q ⊕ K ⊕ Z$ with the prescribed weights. Indeed the previous copy has already projected onto its $x$-group, whereas the next copy still contains its entire subspace $S$. The last group has kernel $Q ⊕ Z$. Each $y_i$ contributes the index $I(pi,S)$ exactly once. All the other projections are on direct summands, of index zero.

  Choose arbitrary tests on the listed kernels. Attach each auxiliary box to the group where its test is used. Apply #xr("glue-chain") to get a test for the whole sum. With $X=(S,a)$, $P=(Q,a_x)$ and $D=(K,a_y)$ this gives
  $ Psi((X ⊕ Z)^n) &>= Psi(D)+(n-1)Psi(P ⊕ D ⊕ Z) \
      &quad +Psi(P ⊕ Z)+n I(pi,S). $
  First apply this inequality with each object replaced by $k$ copies, projecting the $k$ copies in parallel. Divide by $n k$ and let $n$ tend to infinity for fixed $k$. The two end terms disappear and the result is
  $ Phi(X ⊕ Z)>=frac(Psi((P ⊕ D ⊕ Z)^k),k)+I(pi,S). $
  Take the supremum over $k$. Using only one copy at this last step would lose the possibility of mixing different copies in the tests.

  For $g$ use the same lists on $n$ copies of the graph, now with the target coordinates retained and the source coordinates omitted at the projection step. Before taking any supremum, apply the inverse shear of #xr("weighted-ops") to *all* copies of the graph test. A row of the list may now involve several copies, but its absolute row sum still satisfies its assigned bound. The shear on one pair of coordinate groups therefore costs at most the same $L(g;a,b)$ as before. The extra zero target coordinates can all be made auxiliary. The change of $Delta$ is $n I(f,S)$ by the block diagonal formula. Thus the preceding argument works with the term $n I(pi,S)$ replaced by $n(I(g,S)-L(g;a,b))$ and the two pieces replaced by $(K_g,a),(g S,b)$. The argument with $k$ copies and the two limits is unchanged.
]

#source[The use of successive copies to put a kernel and an image into one test is related to project 11, #raw("M26188.w781360"). The upper bound on repeated tests plays the role of #raw("M66127.w441843.le"). The weighted rational formulation and the common change of coordinates above permit arbitrary additional summands and a zero error for coordinate projection.]

#problems[
#exercise([The gain from rational lists])[
  Consider a test in #xr("auxiliary-gain") in which all earlier pivot coefficients entering a primary row vanish. Show its score after the auxiliary subtraction is at most $Psi(S,0)$. Approximate $exp(-a_i)$ from below by rational column scalings, leaving the primary weights zero and changing the auxiliary weights from $a_k$ to $a_k-L_k$.
]

#exercise([The order of omission])[
  For three copies, write out the subspace after each of the four projections in #xr("contextual"). Compute all the kernels and verify the index of each projection.
]

#exercise([A single radius])[
  Put $S=W$ and let $g$ multiply by $q in QQ^times$. Verify #xr("weighted-ops") explicitly using the exact values of $Psi(W,t)$ and $Psi(0,t)$ and find a limiting choice of target weight giving equality.
]
]
