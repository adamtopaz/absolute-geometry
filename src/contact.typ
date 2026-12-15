#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= Arithmetic contact of two flags <ch-contact>

#intro[Take the graph of the squared distance between two rays, with time as the horizontal coordinate. Its quadratic term records the generic directions. We compute the linear term in three ways, by induced degrees, by successive indices and by addition of filtrations. The last description introduces a local term in the arithmetic estimates.]

== Two orders of approach <sec-contact>

Use finite filtrations $X,Y$ in $m$ coordinates, at first at one prime $p$. Use the notation of #xr("sec-ray-map"), with steps $U_i,V_j$, pure representatives $P_i,Q_j$, and weights $x_i,y_j$ for $0<=i<=k$, $0<=j<=l$. Write $Delta x_i=x_i-x_(i-1)$ for $i>0$, and similarly for $y$. As before $P_(k+1)=Q_(l+1)=0$. Set
$ W_(i j)=sat(P_i+Q_j), quad
  c_(i j)^Y=rel(W_(i j),Q_j+W_(i,j+1)). $
Define the *directed contact* by
$ B_p (X,Y)=sum_(i=1)^k Delta x_i sum_(j=1)^l c_(i j)^Y. $
Interchange the flags for $B_p (Y,X)$. These quantities do not change on translating either filtration. The superscript indicates the chain from which a successive quotient is taken. All the indices are nonnegative. For the moment we allow infinity.

#thm([Contact in a Busemann function],key:"contact-busemann")[
  As $u$ increases from zero,
  $ beta_X (L(u Y))-u ⟨X,Y⟩ arrow.t B_p (X,Y) $
  monotonically. Centering both flags gives exactly the same difference.
]

#proof[
  Put $A=L(u Y)$ and $T=u y_l$. For $P=P_i$, compute the induced degree using the upper bound $A<=O_T$,
  $ ell_P (A)=ell(A)+T r(P)-ell(A+P[T]). $
  Indeed take a common lower floor $O_(-M)$ with $-M<=T$. The length added to $A$ by $P[T]$ is $(M+T)r(P)$ less the length of $A sect P[T]$ above $P[-M]$. This is the formula by #xr("sec-sub-deg").

  The lattice $A+P[T]$ is formed from $P+Q_j$ at heights $u y_j$. Replacing these by $W_(i j)$ gives a lattice of degree
  $ u av(Y)+T r(P)-u ⟨1_(U_i),Y⟩, $
  since the sum of the generic cuts at a threshold is the join with $U_i$ up to the last weight. Equivalently, expand the rank of each join by modularity in #xr("finite-index"). Thus $ell_P (A)-u ⟨1_(U_i),Y⟩$ is exactly the degree lost by omitting the saturations. By #xr("finite-index") this loss tends to $sum_(j=1)^l c_(i j)^Y$, since $P<=W_(i,j+1)$.

  Multiply by $Delta x_i$ and sum. The bottom weight contributes $x_0 ell(A)=u x_0 av(Y)$ on both sides of the comparison by #xr("flag-degree"). The difference is concave in $u$ by #xr("busemann-estimates") and everywhere nonnegative. A concave function bounded below on the positive half-line is nondecreasing. Finally translating $X$ adds the scalar term to the Busemann function and the pairing alike. Translating $Y$ changes $A$ by a scalar translation and changes $ell_P (A)$ by that translation times $r(P)$. These terms cancel as well.
]

#ex([One jump each])[
  If $X=x 1_U$ and $Y=y 1_V$ with $x,y>0$, then
  $ beta_X (L(u Y))=u x y r(U sect V)+x iota_(u y) (P(U)+P(V)). $
  Thus $B_p (X,Y)=x iota(P(U)+P(V))$, whereas $B_p (Y,X)=y iota(P(U)+P(V))$. Although the scalar product of the generic directions is symmetric, the order of taking the two limits matters.
]

== The linear term of squared distance <sec-linear-term>

#thm([Contact from metric data],key:"contact-metric")[
  The following quotient increases to the indicated limit as $u arrow.r infinity$,
  $ frac(u^2 d(X,Y)^2-d_L (L(u X),L(u Y))^2,2u)
     arrow.t B_p (X,Y)+B_p (Y,X). $
]

#proof[
  For any $s in RR$ put
  $ E_s (u)=u D(X,Y;s)-D_(u s) (L(u X),L(u Y)). $
  By the reflection identity in #xr("sec-relative-weights") interchanging $X,Y$ and negating $s$ leaves the value unchanged. By the distance formulas and the substitution $t=u s$, the quotient in the theorem is $integral_RR E_s (u) dif s$.

  As in #xr("ray-limit"), $E_s$ is a finite-list degree loss for the ordered union of $x_i$ and $y_j+s$. In the replacement formula of #xr("finite-index") each earlier term, after translation down from the current height, decreases as $u$ increases. Hence every loss increases, with limit the sum of the successive indices. The integral passes to the limit by monotone convergence.

  Apart from finitely many $s$, the two lists have no coincidences. Consider the replacement at the level $y_j+s$. If
  $ x_(i-1)<y_j+s<x_i, $
  the current profile is $P_i+Q_j$ and the next pure profile is $W_(i,j+1)$. The limiting increment is $c_(i j)^Y$. For $j=0$ it is zero by $Q_0=O$. For a level outside the range of the $x_i$ it is zero since the current sum is either the whole lattice or already pure. The interval in $s$ has length $Delta x_i$. The replacements at the $y$-levels therefore integrate to $B_p (X,Y)$. Those at the $x$-levels give $B_p (Y,X)$.
]

#cor([Adelic contact],key:"contact-adelic")[
  Suppose every cut of the two filtrations is a finite rational question. Then
  $ B(X,Y)=sum_p B_p (X,Y) log p < infinity. $
  The two preceding limit formulas hold after summing their differences over the primes with weights $log p$. In particular,
  $ sum_p (u^2 d(X,Y)^2-d_(L,p) (L_p (u X),L_p (u Y))^2) log p
     <=2u(B(X,Y)+B(Y,X)) $
  for every $u>0$.
]

#proof[
  Each $c_(i j)^Y$ is bounded by $iota(P_i+Q_j)$. Use #xr("finite-height") on the addition matrix applied to the direct sum of $U_i$ and $V_j$. The weighted series are finite, and the limits follow by monotone convergence.
]

For the two lines in #xr("sec-asymptotic-rays"), each directed contact equals $e$. This accounts for the coefficient $-4e$ in that calculation. More generally the limiting quotient needs no choice of a basis for either filtration.
== Addition on the grid <sec-contact-grid>

Assume henceforth that all steps are finite rational questions. For a set $I$ of cells $(i,j)$ closed under *increasing* the indices, put
$ R(I)=sum_((i,j) in I) (P_i sect Q_j), quad
   W(I)=sat(R(I)), quad h(I)=iota(R(I)). $
The order convention is reversed from #xr("grid") because our weights are listed from lowest to highest. A rectangle of the form $i>=a,j>=b$ gives the pure profile $P_a sect Q_b$, so $h$ vanishes on these rectangles. Every $h(I)$ is finite and summable over the primes with weights $log p$ by #xr("finite-height") for the addition matrix on the direct sum of the intersections.

For the generic sum $X joinP Y$ the cuts have pure representatives $W(I_t)$ where
$ I_t=braces((i,j):x_i+y_j>=t). $
The discrepancy of the integral sum is
$ C_p (X,Y)=integral_RR h(I_t) dif t. $
It is symmetric in the flags and invariant under scalar translations. It vanishes if either filtration is scalar. The integral is a finite sum supported between the lowest and highest sums of weights.

#lem([Concavity of the discrepancy],key:"grid-contact")[
  The function $h$ is supermodular on sets of cells closed under increasing the indices. The integral $C_p$ is a nonnegative concave homogeneous function of the two lists of weights, with the chains fixed and the order of weights preserved. In particular $C_p (s X,t Y)$ is nondecreasing in each of $s,t>=0$.
]

#proof[
  At precision $a>0$ the image of $R(I union J)$ is the sum of the images, whereas the image for the intersection of the sets is contained in their intersection. Hence $F_a (R(I))$ is submodular in $I$. Generic rank is modular by #xr("grid"). Subtracting from $a$ times that rank and passing to the limit gives
  $ h(I)+h(J)<=h(I union J)+h(I sect J). $

  More generally, assign any scores to cells increasing in both indices. List cells in order of decreasing score, respecting the partial order at ties so that the sets of the first $n$ cells are allowed sets. Telescoping the integral of $h$ on score superlevel sets expresses it as a sum of scores times the increments of $h$ along this list. The first and last sets, empty and full, have value zero. The same linear expression for any *other* admissible ordering is at least this integral. Indeed for any superlevel set $I$ the increments assigned to cells in $I$ sum to at least $h(I)$, since inserting just those cells in their given order has smaller or equal increments by supermodularity. Multiply by successive gaps of scores and sum. The total of the increments is zero, so negative scores cause no problem.

  The integral is thus the minimum of finitely many linear forms. Apply this to the scores $x_i+y_j$. Repeated weights are allowed by the same formula. For the last assertion use nonnegativity and concavity on each half-line.
]

#thm([The two eventual values],key:"contact-grid")[
  For all sufficiently large $s$ one has
  $ C_p (X,s Y)=B_p (X,Y), quad C_p (s X,Y)=B_p (Y,X). $
  In particular $C_p (X,Y)<=min(B_p (X,Y),B_p (Y,X))$. The choice of $s$ can be made uniformly over the primes.
]

#proof[
  Suppose the smallest positive gap of the weights of $s Y$ exceeds $x_k-x_0$. If $Y$ is scalar the claim is immediate. We now read the sums of weights one row at a time. Between consecutive rows the active cells form a rectangle, of discrepancy zero. Within row $j$, for $s y_j+x_(i-1)<t<=s y_j+x_i$, the integral sum is
  $ Q_(j+1)+(P_i sect Q_j). $
  Thus the coefficient of $Delta x_i$ in the integral is the sum over $j=0,...,l$ of the indices of these profiles.

  Fix $P=P_i$ and abbreviate $W_j=sat(P+Q_j)$. Put
  $ a_j=iota(P+Q_j), quad d_j=iota(Q_(j+1)+(P sect Q_j)). $
  We claim
  $ a_j+d_j=c_(i j)^Y+a_(j+1). $
  Indeed passing from $W_j$ to $Q_j+W_(j+1)$ costs $c_(i j)^Y$. The remaining distance down to $P+Q_j$ is
  $ rel(W_(j+1),W_(j+1) sect (P+Q_j)). $
  The lower term equals $P+(Q_j sect W_(j+1))$ by modularity. Its length above $P+Q_(j+1)$ is
  $ rel(Q_j sect W_(j+1),(P sect Q_j)+Q_(j+1))=d_j. $
  For the last equality use modularity in the generic lattice to identify the upper term as the saturation of the lower one. This proves the claim. Summing over $j$ cancels the $a_j$, since $a_0=a_(l+1)=0$. Also $c_(i 0)^Y=0$. This gives exactly the directed contact of #xr("sec-contact"). The second identity follows by symmetry and the bounds by #xr("grid-contact").
]

#source[For unary finite filtrations $C_p$ is the local term #raw("M69642.v345744") of project 11. The supremum there ranges over finitely many decompositions of a threshold as a sum. Each intersection of the corresponding two cuts occurs among the active grid cells. Conversely each active cell is contained in one of these intersections, by taking the first threshold to be its first weight. Thus the finite grid computes the full supremum. The weighted sum of the discrepancies occurs in #raw("M69642.w354763").]

#problems[
#exercise([The contact of two lines])[
  For primitive columns $v,w in ZZ^2$ of nonzero determinant and weights $x,y>0$, compute $sum_p C_p (x 1_(QQ v), y 1_(QQ w))log p$ in terms of the determinant. Recover the directed contacts by scaling one weight at a time.
]

#exercise([An intersection test])[
  Show that $C_p (X,Y)=0$ if and only if every integral sum $R(I_t)$ is pure. Prove that $B_p (X,Y)=0$ forces $P_i+Q_j$ pure for every $i,j$, and deduce that $B_p (Y,X)=0$ as well.
]

#exercise([A piecewise linear function])[
  Determine all possible break points of $s |-> C_p (X,s Y)$ from the two sets of weights. Show that the slopes form a decreasing sequence ending at zero and that the initial slope is $B_p (Y,X)$.
]
]
