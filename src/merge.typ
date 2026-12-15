#import "style.typ": *
#let Hb=math.op("H₂")
#let rel=math.op("rel")
#let osc=math.op("osc")

= Heights of filtrations <ch-merge>

#intro[There is an arithmetic cost to adding two filtrations. At the finite primes it measures the failure of sums of integral representatives to be pure. At the real place it is a cost of comparing two cuts. We will sort the cuts so that all the finite costs are recovered exactly. An entropy estimate at each stage of the sort will give an error independent of the number of steps.]

== Integrating a height <sec-flag-height>

Throughout this chapter and the next we work on the rational object $W$ of rank one. Call a filtration *finite* here if it has finitely many weights and all its cuts are finite rational questions. Set
$ D(X)=integral_RR h(X(t)) dif t. $
This is a finite sum since $h(0)=h(W)=0$. In the notation of #xr("sec-ray-map"),
$ D(X)=sum_(i=1)^k (x_i-x_(i-1)) h(U_i). $
It is nonnegative, unchanged on translating all the weights, homogeneous under nonnegative dilations and invariant under the sample group. For fixed steps it is linear on the cone of ordered weights, including coincidences. Write $osc(X)=x_k-x_0$.

#prop([Rounding an observation],key:"cost-gaussian")[
  Let $X=F_x$ be the filtration attached to a signed observation, with weight of standard deviation $sigma$. Round each weight down to the grid $theta+delta ZZ$, $delta>0$, and then truncate to $[-A,A]$, $A>=0$. The resulting filtration $Y$ is finite and
  $ D(Y)<=4 sqrt(pi) sigma+delta log 2. $
]

#proof[
  For $-A<t<=A$ the cut is
  $ Y(t)=X(theta+delta ceil((t-theta)/delta)). $
  All these cuts are generators, and there are only finitely many. Outside this range the cuts are full or zero. If $sigma=0$ the filtration is scalar. Otherwise let $Z$ be a centered Gaussian of standard deviation $sigma$ and put $f(t)=Hb(Prob(Z>=t))$. By #xr("signed-rank") and #xr("height-source"),
  $ D(Y)<=delta sum_(j in ZZ) f(theta+j delta). $
  The function $f$ is even, decreases on the positive half-line and has maximum $log 2$. Each superlevel interval of positive level contains at most its length divided by $delta$, plus one, grid points. Integrating over levels bounds this sum with its factor $delta$ by $integral_RR f(t) dif t+delta log 2$.

  For $0<=q<=1$ one has
  $ Hb(q)<=q log(e/q)<=2 sqrt(q), $
  by $-(1-q)log(1-q)<=q$ and maximization, with continuous values at zero. For $t>=0$ use $Prob(Z>=t)<=exp(-t^2/(2 sigma^2))$, obtained by applying Markov's inequality to $exp(t Z slash sigma^2)$. Thus the integral is at most
  $ 4 integral_0^infinity exp(-t^2/(4 sigma^2)) dif t=4 sqrt(pi) sigma. $
]

The estimate depends on the original standard deviation even if the truncation interval is very large. We now turn to the addition of arbitrary finite filtrations.

== The integral grid <sec-profile-grid>

Use the grid of #xr("sec-contact-grid") for $X,Y$. Thus $I$ runs over sets of cells closed under increasing the indices, $E(I)$ is the generic sum of intersections, and at a prime $p$
$ R(I)=sum_((i,j) in I)(P_i sect Q_j), quad
   W(I)=P(E(I)), quad d_p (I)=rel(W(I),R(I)). $
We suppress the prime on the profiles. The generic rank $r(E(I))$ is the probability of $I$ under the cell law $mu$ of #xr("grid"), with the orders reversed. The function $d_p$ was denoted by $h$ in #xr("sec-contact-grid").

#lem([Two integral chains],key:"integral-grid")[
  One has
  $ R(I union J)=R(I)+R(J), quad R(I sect J)=R(I) sect R(J). $
]

#proof[
  Only the intersection needs proof. Each row $i$ contributes $P_i sect Q_(a_i)$, where $a_i$ is the smallest allowed column, using the zero term for an empty row. The $a_i$ are nonincreasing. Proceed by induction on the number of rows. With one row the assertion follows from nesting.

  Write $R(I)=A+T$ for the first row and the remaining rows, and similarly $R(J)=B+S$. We may suppose $A<=B$. The next row lies inside $P_1$, and $B sect P_1<=S$ by the ordering of the columns. Therefore
  $ (A+T) sect (B+S)
      =A+(T sect (B+S))=A+(T sect S) $
  by modularity and $T<=P_1$. The first row for the intersection is $A$, and induction gives the assertion for the remaining rows.
]

#prop([Exact cost of a comparison],key:"grid-comparison")[
  With $U=E(I), V=E(J)$ one has
  $ d_p (I union J)+d_p (I sect J)
       =d_p (I)+d_p (J)+iota(P(U)+P(V)). $
]

#proof[
  Apply the splitting of relative length from #xr("index-chain") to addition on the inclusion
  $ R(I) ⊕ R(J) <= P(U) ⊕ P(V). $
  The kernel length is $d_p (I sect J)$ by #xr("integral-grid") and the compatibility of pure representatives with intersection. The image length is the length of $P(U)+P(V)$ over $R(I union J)$. Its sum with the last index of the assertion is $d_p (I union J)$. Add the kernel and image lengths to obtain $d_p (I)+d_p (J)$.
]

Set
$ F(I)=h(E(I))+sum_p d_p (I) log p. $
All sums converge by #xr("finite-height"). On an upper rectangle this is simply the height of the corresponding intersection. Replacing $I,J$ by $I union J,I sect J$ will be called a *comparison*. Put
$ t=min(mu(I without J),mu(J without I)), quad d=1-mu(I union J). $

#cor([Entropy cost],key:"sort-cost")[
  A comparison increases the sum of the two values of $F$ by at most
  $ (d+t) Hb(t/(d+t)) <= Hb(t) <= t log(e/t), $
  with the limiting conventions at zero.
]

#proof[
  The exact cost formula combines with #xr("height-sum"), since $d+t=1-max(r(U),r(V))$ and $t=r(U+V)-max(r(U),r(V))$. The first expression increases with $d$, and $d<=1-t$.
]

== Sorting two lists of cuts <sec-sort>

Suppose first that, after translations, the two lists of weights belong to
$ 0, delta, 2 delta, ..., n delta, $
where $n$ is a power of two. On the grid let $x,y$ be the weights in units of $delta$. Start with the following $2n$ sets, in the displayed order,
$ braces(x>=1),...,braces(x>=n), quad
   braces(y>=n),...,braces(y>=1). $
For any given cell the membership bits are a prefix of $x$ ones, a string of zeros and a suffix of $y$ ones. On the circle of positions the ones are consecutive.

#lem([Merging the lists],key:"merge-lists")[
  For a list of length $2m$ compare each of the first $m$ sets with the set $m$ places later, placing the union first and the intersection second. Do this recursively in the two halves until each list has length one. The output from our initial list consists, in order, of the sets
  $ braces(x+y>=j), quad 1<=j<=2n. $
  After $s$ stages, at each fixed cell at most one of the $2^s$ lists is nonconstant, and its ones are consecutive on the circle of its positions.
]

#proof[
  On a circle of length $2m$ let a consecutive interval contain $a$ ones. If $a<=m$, its projection modulo $m$ has length $a$ and no position is occupied twice. The first half receives this interval and the second half is empty. If $a>=m$ the first half is full and the second receives the interval of double occupancy, of length $a-m$. It follows inductively that the full lists precede the possible mixed one and the empty lists follow it. The number of ones is preserved, proving the assertion.
]

#ex([Four steps])[
  For $n=4$, $x=2$ and $y=3$, the membership bits pass through the following lists. Vertical strokes separate the lists for the next stage.
  $ mono("11000111") arrow.r mono("1111|0100") arrow.r
       mono("11|11|01|00") arrow.r mono("11111000"). $
  The operations on sets are the same at every cell. A single sorting procedure therefore treats the entire grid.
]

== A bound independent of the mesh <sec-no-mesh>

Write
$ C(X,Y)=sum_p C_p (X,Y)log p, quad
   C_p (X,Y)=integral_RR d_p (braces(x_i+y_j>=u)) dif u, $
where $x_i,y_j$ are in the original units. Recall that $X joinP Y$ uses these same superlevel sets for its generic cuts.

#thm([Height of a sum],key:"height-merge")[
  For any finite filtrations $X,Y$,
  $ D(X joinP Y)+C(X,Y)<=D(X)+D(Y)
    +c max(osc(X),osc(Y)), $
  where
  $ c=sum_(s=0)^infinity Hb(2^(-s-1))<=1+2log 2. $
]

#proof[
  On the grid just considered the initial sum of the values of $F$, multiplied by $delta$, is $D(X)+D(Y)$, since each cut is a rectangle. By #xr("merge-lists") the final sum multiplied by $delta$ is $D(X joinP Y)+C(X,Y)$. We estimate the increase one stage at a time.

  At stage $s$, starting at zero, there are $n$ comparisons, in lists of length $2m$ for $m=n slash 2^s$. At each cell at most $m$ comparisons involve unequal bits, since only one list can be mixed. Taking expectations under $mu$ gives
  $ sum_"comparisons" 2t <=sum_"comparisons" mu(I triangle J)<=m, $
  with $triangle$ denoting symmetric difference. By #xr("sort-cost"), concavity of binary entropy and its monotonicity up to $1 slash 2$, the cost at this stage is at most
  $ n Hb(m/(2n))=n Hb(2^(-s-1)). $
  Summing gives $c n delta$ after restoring the units. The numerical bound follows by using $q log(e/q)$ and summing geometric series.

  In general translate both minima to zero and let $M$ be the larger oscillation. If $M=0$ the assertion is immediate. Use grids with $delta=M slash n$ and round both sets of weights down. For a fixed pair of chains $D(X)$ and $D(Y)$ are continuous in the weights. The other two terms are also continuous. Indeed the superlevel sets on the grid can change under a perturbation of size $eta$ in each list only within $2 eta$ of one of the finitely many sums, and $F$ has a finite maximum over this grid. Let $n$ tend to infinity through powers of two.
]

#source[In project 11 the first two estimates in #raw("M69642.w339979") are #raw("w461594") and #raw("w292158"). Rounding and truncation are #raw("M59505.v189190") and #raw("v311397"). Compare #raw("M58553.w702102") and #raw("w540784"). The latter uses an error $96 R log(2 R slash delta)$ for a common grid of mesh $delta<=R$ in $[-R,R]$. Here #xr("height-merge") gives at most $2(1+2log 2)R$ even for unequal meshes. This uses the particular height of #xr("global-height") and the rank dependence of #xr("height-sum").]

#problems[
#exercise([A degenerate comparison])[
  Suppose $U+V=W$. Check that the sharper error in #xr("sort-cost") is zero for the corresponding sets $I,J$. Interpret this in terms of sorting two one-jump filtrations.
]

#exercise([One chain])[
  If all the cuts form one chain, prove that $C(X,Y)=0$ and $D(X joinP Y)=D(X)+D(Y)$. Which comparisons can cost anything?
]

#exercise([A bound by the number of steps])[
  With the two chains fixed, explain how a sum of the cruder costs $log 2$ would give an error $n delta log(2n)$. Locate the information lost by this estimate.
]
]
