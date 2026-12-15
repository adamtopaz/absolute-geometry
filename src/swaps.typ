#import "style.typ": *
#let sd=math.op("sd")
#let rel=math.op("rel")

= Independent modifications at primes <ch-swaps>

#intro[Equip the rank-one object with a new integral model at each of finitely many primes. We will bound the largest degree of its subspaces when the local changes are made on independent samples. The bound is a version of the variance inequality obtained by resampling one coordinate at a time. It matters that exchanging a sample preserves the global height even when it moves a local model.]

== Changing the local model <sec-adelic-model>

#defn([A modification],key:"modification")[
  Let $nu$ consist of a finite set $T$ of primes and a degree-zero point $A_p in cal(X)_1$ at each $p in T$. Use the original lattice $O$ elsewhere. For a finite unary question $U$ and a finite filtration $X$ put
  $ ardeg_nu (U)&=-h(U)+sum_(p in T) ell_(P_p (U)) (A_p) log p, \
    F_nu (X)&=-D(X)+sum_(p in T) beta_X (A_p) log p. $
]

The new degree is zero on $0$ and $W$. The flag formula #xr("flag-degree") gives
$ F_nu (X)=integral_RR ardeg_nu (X(t)) dif t. $
In particular $F_nu (1_U)=ardeg_nu (U)$. One may translate the weights by a constant, and $F_nu$ is homogeneous for nonnegative dilations. The local functions $beta_X$ and $b_X$ agree on the degree-zero points.

#lem([The local defect],key:"model-defect")[
  At a single prime and for any $A in cal(X)_1$ write $e(U)=ell_(P(U))(A)$. Then
  $ e(U)+e(V)<=e(U+V)+e(U sect V)+iota(P(U)+P(V)). $
]

#proof[
  First bound $A$ between $O_(-M)$ and $O_M$. For each $U$ take
  $ L_U=A sect P(U)[M], quad N_U=P(U)[-M]. $
  The two relative lengths $rel(L_U,N_U)$ and $rel(L_V,N_V)$ add to
  $ rel(L_U+L_V,N_U+N_V)+rel(L_(U sect V),N_(U sect V)), $
  by splitting along the addition map as in #xr("grid-comparison"). The sum of the $L$'s lies in $L_(U+V)$. The sum of the $N$'s lies under $N_(U+V)$ with the indicated index, since translation preserves relative lengths. Insert this intermediate term after enlarging the upper profile to $L_(U+V)$. Subtract $M(r(U)+r(V))$ and use modularity of rank. This proves the result for bounded $A$. Now pass to the limit by #xr("sec-sub-deg").
]

#prop([Contact pays for the change],key:"model-contact")[
  At each prime,
  $ beta_X (A)+beta_Y (A)<=beta_(X joinP Y) (A)+C_p (X,Y). $
  For any $nu$ and $0<=t<=1$, with $M_t=(1-t)X joinP t Y$,
  $ F_nu (M_t) >= & (1-t)F_nu (X)+t F_nu (Y) \
                   & -67((1-t)sd(X)+t sd(Y)). $
]

#proof[
  In the grid notation of #xr("sec-profile-grid") the function
  $ I |-> e(E(I))+d_p (I) $
  is supermodular by #xr("model-defect") and #xr("grid-comparison"). Its extension to increasing scores by summing the scores times the successive increments is concave and homogeneous by #xr("supermodular") with the grid order reversed. It is therefore superadditive. On the separate scores $x_i$ and $y_j$ all superlevel sets are rectangles, so the extension has values $beta_X (A)$ and $beta_Y (A)$ by #xr("flag-degree"). On their sum the extension has value $beta_(X joinP Y) (A)+C_p (X,Y)$. This proves the first assertion.

  Apply it to $(1-t)X,t Y$. After weighting by $log p$ and summing over $T$, the loss is at most $C((1-t)X,t Y)$. This amount is available on the left of #xr("height-interpolate"). Subtract the height to get the result.
]

== The effect of a single exchange <sec-exchange>

Use disjoint finite blocks $I_1,...,I_B$ of the universal sample and a partition $T=T_1 union dots union T_B$ of the primes involved. The following hypothesis suffices. For $p in T_i$ assume $A_p$ fixed by permutations of the coordinates outside $I_i$ which exchange equal alphabets, moving only finitely many coordinates. Define
$ G_i (X)=sum_(p in T_i) beta_X (A_p)log p, quad
   a_i=sum_(p in T_i) d_L (A_p,O) log p. $
Since every Busemann function vanishes at $O$, #xr("busemann-estimates") gives
$ abs(G_i (X)-G_i (Y))<=a_i d(X^circ,Y^circ). $
In particular $F_nu (X)<=sd(X) sum_i a_i$ by nonnegativity of $D$. We seek the saving from independence.

#lem([Resampling],key:"swap-cube")[
  Given a centered finite $X$, there are $B+1$ commuting involutions $g_0,...,g_B$ of the sample such that for $d_i=d(X,g_i X)$ and $a_0=0$,
  $ sum_(i=0)^B d_i^2>=2 norm(X)^2, quad
    F_nu (g_i X)>=F_nu (X)-a_i d_i. $
]

#proof[
  Take a finite block supporting all questions in $X$, enlarged to contain the $I_i$. Call the remaining coordinates of this block $I_0$. Exchange each $I_i$ with its own fresh copy by $g_i$, taking the identity for an empty block. This uses the supply of independent coordinates of each alphabet in #xr("sec-universal-stream"). The exchanges commute, and all are isometries. Every term $G_j$ with $j!=i$ is unchanged by the $i$-th exchange, by equivariance of the local construction. Also $D$ is unchanged. The Lipschitz estimate proves the assertion for $F_nu$.

  Apply #xr("cube") to the vertices obtained from $X$ by all subsets of the exchanges, in the CAT(0) space of #xr("cat0"). Each edge in direction $i$ has length $d_i$. Every long diagonal has the same length as that from $X$ to its copy on fresh coordinates. This copy has independent weight by #xr("signed-product") applied to every pair of cuts. The squared distance is therefore $2 norm(X)^2$, since both weights have mean zero. There are as many long diagonals as edges of each one direction. This proves the inequality.
]

The fixed-point requirement here concerns the permutations used for exchanges. In particular we have not assumed that an arbitrary signed flag on $I_i$ is invariant under all transformations preserving the projection to $I_i$. Recall the example in #xr("sec-signed-flags").

== An inequality for all finite filtrations <sec-variation-swap>

#thm([Independent local changes],key:"block-bound")[
  Let $a_star=(sum_i a_i^2)^(1 slash 2)$. For $0<t<1$ and every finite filtration one has
  $ F_nu (X)<= (frac(sqrt(2) a_star,1-t)+frac(67(B+1),t(1-t))) sd(X). $
  In particular, for $B>=1$,
  $ F_nu (X)<=(2 a_star+715 B)sd(X). $
  Both bounds hold if the exchange groups are conjugated by a single sample permutation.
]

#proof[
  Let $M$ be the supremum of $F_nu$ on the centered finite filtrations of norm one. This set is nonempty by the existence of nontrivial observation cuts. The supremum is finite by the preliminary estimate. The conclusion is immediate if $M<=0$. Otherwise $F_nu (Z)<=M sd(Z)$ by homogeneity and translation invariance, also for scalar $Z$.

  Choose a centered unit $Y$ with $F_nu (Y)>=M-eps$, and perform the exchanges of #xr("swap-cube"). The interpolant $Y_i=(1-t)Y joinP t g_i Y$ is centered with
  $ norm(Y_i)^2=1-t(1-t)d_i^2 $
  by the grid identity in #xr("sec-grid-interp"). By #xr("model-contact"),
  $ M sqrt(1-t(1-t)d_i^2)>= F_nu (Y_i)
     >= M-eps-t a_i d_i-67. $
  Since $1-sqrt(1-u)>=u slash 2$ on $[0,1]$, summation yields, with $Q=sum_i d_i^2$,
  $ 1/2 M t(1-t) Q <= t a_star sqrt(Q)+(B+1)(67+eps). $
  Divide by $Q>=2$ and let $eps$ tend to zero. This gives the first estimate. Take $t=1 slash 4$, use $B+1<=2B$ and round the coefficients upward for the second. For a common conjugation pull all local points and the test filtration back by the same permutation. This preserves the degrees and distances.
]

No compactness of the unit sphere or continuity of the global height is used here. A maximizing sequence suffices. The absence of a mesh in #xr("height-deviation") is what permits normalization *after* forming an interpolant.

#cor([An integral grid],key:"block-archive")[
  For $B>=1$, if $a_i<=a$ and the weights are in $[-R,R]$, $R>=0$, then
  $ F_nu (X)<=2 sqrt(B) a sd(X)+715 B R. $
  Consequently for $B>=1$ one has the weaker bound
  $ 5 B^(3 slash 4) a sd(X)+2000 B^(3 slash 2) R log(2+R B a). $
]

#proof[
  Use $sd(X)<=R$ and $a_star<=sqrt(B) a$. For the second estimate use $log 2>1 slash 2$. The case of no primes is immediate.
]

#source[The last bound, with integral weights, is the third requirement #raw("M69642.w107430") in project 11. There the function #raw("w664959") equals $-F_nu$, and invariance under a conjugate of the group fixing the projection is assumed. Compare #raw("M17630.w957898"), #raw("M95182.v983619"), #raw("M35738.w000990") and #raw("M32238.w840329"). In the present proof the norm bound for the height cost allows us to consider just one supremum and its translates.]

== A test for the exponent <sec-lower-swaps>

#prop([The square root is necessary],key:"block-example")[
  For any $B>=1$ and nonnegative $a_i$ there are modifications with these sizes such that
  $ sup_(sd(X)=1) F_nu (X)>=a_star-4 sqrt(pi), $
  where the supremum is over finite filtrations.
]

#proof[
  Take one prime $p_i$ for each block and choose in the block a positive observation of energy one by scaling a full observation on a fair bit. Call its realized filtration $Z_i$. Put
  $ A_(p_i)=L_(p_i) ((a_i slash log p_i) Z_i). $
  It has degree zero and the prescribed size by #xr("rays"). Extension of a positive observation is fixed by every permutation preserving the projection to its block. The points therefore satisfy even the stronger symmetry of the source.

  Assume $a_star>0$. Realize the joint observation obtained by scaling the $i$-th flag by $a_i slash a_star$ and adding on the independent blocks. Its filtration $Z$ has mean zero and norm one, and $⟨Z,Z_i⟩=a_i slash a_star$ by the independent sum law. By #xr("busemann-estimates"),
  $ sum_i beta_Z (A_(p_i)) log p_i >=sum_i a_i ⟨Z,Z_i⟩=a_star. $
  Round $Z$ down and truncate as in #xr("cost-gaussian"), with mesh tending to zero and truncation level tending to infinity. The resulting finite filtrations converge in the cone metric by the Gaussian second moment. Their heights have upper limit at most $4 sqrt(pi)$. Their standard deviations tend to one. Apply the Lipschitz estimate and divide by these standard deviations. If $a_star=0$ the same proof uses any one of the observations as $Z$.
]

#problems[
#exercise([A single subspace])[
  Bound $ardeg_nu (U)$ by #xr("block-bound") in terms of the rank of $U$. How does the result behave near rank zero or one?
]

#exercise([Optimizing the scale])[
  With $a=sqrt(2) a_star$ and $b=67(B+1)$, show that the infimum of the first coefficient in #xr("block-bound") is $(sqrt(a+b)+sqrt(b))^2$. Discuss the range $a_star$ much larger than $B$.
]
]
