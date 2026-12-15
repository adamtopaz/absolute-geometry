#import "style.typ": *
#let err=math.op("E")
#let arch=math.op("A")

= Evaluation at the real place <ch-laurent>

#intro[Near a mark the polynomial coordinates change their relative sizes rapidly. The order-$j$ term of a polynomial evaluated at a small number $u$ is suppressed by $abs(u)^j$. We encode these relative sizes by a row of Laurent monomials. A triangular calculation identifies the part of its discrepancy coming from the mean weight. The remaining part measures the interaction with a second filtration.]

== Restriction of an evaluation map <sec-restricted-row>

Let $f$ be a rational matrix on $S subset.eq W^m$, with image a whole coordinate space $W^n$. For $U subset.eq W^n$ write
$ S_U=S sect f^(-1) U, quad e_f (U)=err(f,S_U). $
Here $S$ is understood in the notation. The cases $U=0,W^n$ give zero and $err(f,S)$ respectively.

#prop([Adjoining an extra summand],key:"extra-row")[
  Let $c in QQ^times$. Form $g(x,y)=f x+c y$ on $S ⊕ U$ and let $K$ be its kernel there. If $pi$ denotes the first projection, then
  $ e_f (U)=err(f,S)-err(g,S ⊕ U)+r(U)log abs(c)-err(pi,K). $
  If all absolute row sums of $f$ are at most $A$, then
  $ 0<=-err(pi,K)<=n log(1+A slash abs(c)). $
]

#proof[
  On $S ⊕ U$ take $M(x,y)=(f x+c y,y)$ with image $W^n ⊕ U$. Its discrepancy is $err(f,S)$, since the shear $(w,y) |-> (w+c y,y)$ preserves $W^n ⊕ U$ and has zero index there. To see the latter, the $j$-th power adds $j c y$, so one common denominator clears all integer powers, positive and negative. By #xr("index-multiplier") the indices of these powers are bounded below. They are $j$ times the index of the shear by the chain rule. Thus the index vanishes.

  Projection of the image onto $W^n$ has discrepancy zero. The composite is $g$, so #xr("error-chain") gives
  $ err(f,S)=err(g,S ⊕ U)+err(M,K). $
  On $K$ the map $M$ is first projection onto $S_U$ followed by $-f slash c$ with zero coordinates adjoined. These maps are injective on the indicated subspaces, which gives the equality. The inverse of $pi$ on $K$ is the graph embedding of $-f slash c$ on $S_U$. Its discrepancy is $-err(pi,K)$. Use the projection bound and #xr("height-graph").
]

This identity converts a restriction on the output into the addition of a new input. The error in dropping the last term remains bounded even as $c$ increases through arbitrarily large rational numbers.

== Laurent coordinates <sec-laurent>

Take an integral filtration $Z$ of finite questions with weights in $[-R,R]$. Write $mu_Z=av(Z)$. For $x in QQ^times$ with $abs(x)>=1$ put
$ S(Z,R)=⨁_(i=-R)^R Z(i), quad
  f_x (v)=sum_(i=-R)^R x^i v_i, quad
  e_x (U;Z,R)=err(f_x,S(Z,R)_U). $
The bottom summand $Z(-R)$ equals $W$, so this map is onto. Throughout the chapter powers may be negative and $lambda=log abs(x)$.

#lem([A bidiagonal kernel],key:"laurent-kernel")[
  Let $M=⨁_(i=1-R)^R Z(i)$, and let $e_i$ denote the inclusion at position $i$. The kernel of $f_x$ on $S(Z,R)$ is the image of the injection
  $ B:M arrow.r S(Z,R), quad
       (v_i)_i |-> sum_(i=1-R)^R (e_i v_i-x e_(i-1) v_i). $
  Its discrepancy satisfies
  $ err(f_x,S(Z,R))=-R lambda+err(B,M). $
]

#proof[
  Write $S=W ⊕ M$ in increasing order of the exponents. The transformation
  $ T(w,v)=e_(-R)w+B v $
  preserves $S$ with inverse preserving it, by triangular elimination and $Z(i) subset.eq Z(i-1)$. The composite $f_x T$ is $x^(-R)$ times the first projection. This proves the kernel formula. Since $T$ is unipotent, $T^j$ for every integer $j$ is an integer linear combination of a fixed finite list of powers of $T-1$, including the identity, by the binomial expansion. Apply the common denominator argument of #xr("extra-row") to get $err(T,S)=0$. The chain rule on $f_x T$ now gives the identity.
]

#thm([The mean weight of a Laurent row],key:"laurent-mean")[
  For $R>=1$ we have
  $ -2R log(1+2R)<=err(f_x,S(Z,R))-mu_Z lambda
       <=(2R+1) log 3. $
  When $R=0$ the difference is zero.
]

#proof[
  The rank of $M$ is $R+mu_Z$ by the sum of the integer tail ranks. The rows of $B$ have at most two entries of absolute value at most $abs(x)$. Thus the row bound of #xr("sec-map-error") with scale $abs(x)$ gives
  $ err(B,M)<=r(M)lambda+(2R+1) log 3. $
  Drop the last output of $B$. The square matrix that remains is triangular with diagonal $-x$ and adjacent entries one. Its inverse has entries of absolute value at most $1 slash abs(x)$, since $abs(x)>=1$. Apply #xr("inverse-cost") and #xr("laurent-kernel"). For $R=0$ the row is the identity.
]

#cor([A restricted Laurent row],key:"laurent-restriction")[
  For a subspace $U$ of rank $u$,
  $ -R u lambda-log 3 <= e_x (U;Z,R)
       <= R u lambda+log(2R+2). $
]

#proof[
  The upper bound uses the scale $abs(x)^R$ in the row estimate. For the lower bound, include $U$ into the bottom coordinate of $S(Z,R)_U$. Composing with $f_x$ gives $x^(-R)$ on $U$. Apply #xr("map-comparison") to the inclusion. It has only one nonzero row, of absolute sum one, and the composite reaches the full image $U$ of the restriction.
]

== The real contribution <sec-arch-term>

For another integral flag $Y$ with weights in $[-R',R']$ set
$ arch_x (Y,Z;R',R)=sum_(i=1-R')^(R')
    (e_x (Y(i);Z,R)-r(Y(i)) mu_Z lambda). $
We keep the radii in the notation. Increasing $R'$ by one contributes the bounded discrepancy of #xr("laurent-mean"), since the new cuts are full and zero. In an application the radii will be fixed by the corresponding section spaces.

#ex([A direction of largest weight])[
  Give $U$ of rank $u$ weight one and the quotient weight zero. Use $R=1$, so $S(Z,1)=W ⊕ W ⊕ U$. The row has coefficients $x^(-1),1,x$. A target in $U$ is attained through the largest coefficient. Apply the same argument to inclusion at the top to get
  $ u lambda-log 3 <= e_x (U;Z,1)<=u lambda+log 4. $
  Since $mu_Z=u$, subtracting the mean term leaves $u(1-u)lambda$ up to a bounded error. For $Y=Z$ and $R'=1$ the other cut is full, so this is also the leading term of the real contribution. The coefficient is the variance of the two weights.
]

#source[The Laurent domain, row and real contribution are #raw("M69642.w258429"), #raw("w872344") and #raw("w731718") of project 11. Compare #raw("M22145.w760739") and #raw("w224457"). The latter gives the upper error $160 R^2 log(2R)$. The two-sided estimate here uses the explicit bidiagonal kernel and the height of #xr("global-height").]

#problems[
#exercise([Radius zero])[
  Compute the real contribution when $Z$ is scalar of weight zero, first for $R=0$ and then with a positive radius. Which error term can survive enlarging the radius?
]

#exercise([A crude uniform estimate])[
  Use #xr("laurent-restriction") to bound $abs(arch_x (Y,Z;R',R))$ by $4R R' lambda+2R' log(2R+3)$.
]
]
