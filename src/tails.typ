#import "style.typ": *
#let sd=math.op("sd")
#let EE=$bb(E)$

= The role of rare weights <ch-tails>

#intro[A very high weight may occur on a subspace of very small rank. A bound by the extreme weights treats that subspace as if it had full rank. We can use the probability of its occurrence twice, first to estimate the frequency of disagreements, then to estimate the uncertainty about where those disagreements occur.]

== The standard deviation bound <sec-cost-norm>

Keep the notation of #xr("ch-merge"). In particular we work on an object of rank one. For a finite filtration set $sd(X)=norm(X^circ)$, the standard deviation of its weight under the rank law. We prove the following refinement.

#thm([Cost in terms of standard deviations],key:"height-deviation")[
  Put $(u,v)$ for the random pair of weights with law $mu_(X Y)$. For any real $a,b$ let
  $ S^2=EE (abs(u-a)+abs(v-b))^2, quad S>=0. $
  Then
  $ D(X joinP Y)+C(X,Y)<=D(X)+D(Y)+67 S. $
  In particular we may replace $S$ by $sd(X)+sd(Y)$.
]

Only the pair law occurs in the *error*. The heights and contacts themselves can depend on information lost on passing to this law. For the argument we use exactly the comparisons of #xr("merge-lists"). Their cost depends on where the two lists are placed inside the sorting procedure.

#ex([An exceptional weight])[
  Let $X=L 1_U$ with $L>=1$ and $r(U)=L^(-2)$. For a second such filtration $Y$, the oscillation bound can grow linearly in $L$. Each standard deviation is at most one. The new bound is uniform even when the integral representatives of the two subspaces have a large index of contact.
]

== Placing the reference weights <sec-circle>

Use a mesh $delta$ and lists of length $n$ as before, with $n$ a power of two. Temporarily use *physical units* for lengths, so the positions of the initial circular list are the multiples of $delta$ in $[0,2N)$ where $N=n delta$. Give each cell two weights $x,y$ between $0$ and $N$, multiples of $delta$. Its ones occupy the half-open interval $[-y,x)$ on the circle. Mark the reference position $N slash 3$ for each weight. Write
$ z=abs(x-N slash 3)+abs(y-N slash 3). $

At a stage with list length $2m$ in physical units, $m=N slash 2^s$. Number its lists by $j=0,1,...,2^s-1$. Put
$ J=floor((x+y)/(2m)), quad j_0=floor((2N slash 3)/(2m)). $
The full lists come before $J$ and the empty ones after $J$. When $J$ is an actual list, its occupied interval starts at $-y$ modulo $2m$ and has length $x+y-2m J$. Indeed projecting an interval to the half-circle preserves the initial position modulo the shorter length, both for single occupancy when the interval is short and for double occupancy when it is long. This proves the formula by induction. When $x=y=N$, $J$ is one past the last list and all lists are full.

#lem([A common direction of comparison],key:"regular-cell")[
  In each comparison at stage $m$ there is one ordering of the two positions for which the bits of every cell with $z<=m slash 6$ are weakly decreasing.
]

#proof[
  The nominal length $2N slash 3-2m j_0$ equals $2m slash 3$ or $4m slash 3$ since $N slash m$ is a power of two. The indicated cells therefore all have $J=j_0$. In this list each endpoint differs from its nominal position by at most $m slash 6$, on the circle.

  If the nominal length is $2m slash 3$, the union of these half-open intervals is contained in a half-open interval of length $m$. Of two opposite positions at most one can be occupied by any of these cells. Put it first. If the nominal length is $4m slash 3$, apply the same argument to the complementary intervals and put the possibly vacant position last. All other lists are constant for these cells.
]

For a comparison the smaller disagreement probability $t$ of #xr("sort-cost") is therefore at most the probability of a disagreement on a cell with $z>m slash 6$. Moreover an unequal pair requires $J$ to be the number of the list under comparison. Put
$ q_j=Prob(z>m slash 6, J=j), $
allowing all integer $j$ and setting missing probabilities to zero. At most $m slash delta$ comparisons take place in list $j$. Since $phi(t)=t log(e/t)$ is increasing on $[0,1]$, with $phi(0)=0$, the cost of this stage, in physical units, is bounded by
$ m sum_(j in ZZ) phi(q_j). $
The location of a rare cell also limits its contribution. Put
$ w_0=1, quad w_k=16 k^2 quad (k!=0). $

#lem([A second moment for the active lists],key:"list-moment")[
  We have $sum_j q_j w_(j-j_0)<=36 EE z^2 slash m^2$.
]

#proof[
  At $j=j_0$ use $z>m slash 6$. To reach $J=j_0+k$ with $k!=0$, the sum of the weights must move at least $2m slash 3+2m(abs(k)-1)$ from $2N slash 3$. Thus $z>=(2m slash 3) abs(k)$. In both cases $m^2 w_k<=36 z^2$ on the indicated event. Sum over these disjoint events.
]

== Summing the uncertainties <sec-uncertainty>

The next bound uses a Gaussian sum over the *indices of the lists*. No assumption on the distribution of the two input weights is needed.

#lem([A dyadic entropy bound],key:"dyadic-entropy")[
  Suppose $sum q_j<=1$ and $sum q_j w_(j-j_0)<=t^(-2)$ with $t>0$. Then
  $ sum_j phi(q_j)<=cases(
    5/2+log(1 slash t) & "if" t<=1,
    t^(-2)(2+2log t) & "if" t>=2
  ). $
  The two ranges suffice when $t$ is a power of two.
]

#proof[
  For any $c$ we have $phi(q)<=c q+exp(-c)$ by maximization over $q>=0$. If $t<=1$ choose $c=t^2 w_(j-j_0)+log(1 slash t)$. The linear terms contribute at most $1+log(1 slash t)$. The remaining terms sum to at most
  $ t(1+2 integral_0^infinity exp(-16 t^2 u^2) dif u)
      =t+sqrt(pi)/4<=3/2. $
  For $t>=2$ choose $c=2(log t)w_(j-j_0)$. The linear terms contribute at most $2t^(-2)log t$. The exponentials sum to at most $2t^(-2)$ since
  $ 2 sum_(k>=1) t^(-32 k^2) <=2 sum_(k>=1) t^(-4k)
   =2/(t^4-1)<=t^(-2). $
]

#proof(what:[Proof of the standard deviation bound])[
  Choose $S'>S$ and put $T=6 S'$. Take $N$ a sufficiently large power of two times $T$ that the translated weights
  $ u-a+N slash 3, quad v-b+N slash 3 $
  all lie inside $(0,N)$. Round down to the mesh $delta=T slash 2^l$, giving $x,y$. For all sufficiently large $l$ we have $EE z^2<=(S')^2$ by convergence on a finite set.

  At each stage take $t=m slash T$, a power of two. By #xr("list-moment") the hypothesis of #xr("dyadic-entropy") holds. Multiply its bound by $m$ and sum over stages. The total cost divided by $T$ is at most
  $ &sum_(k>=0) 2^(-k)(5 slash 2+k log 2)
    +sum_(k>=1) 2^(-k)(2+2 k log 2) \
   &quad =7+6 log 2. $
  Let $l$ tend to infinity as in #xr("height-merge"), and then decrease $S'$ to $S$. All three height terms and the contact are unchanged by the initial translations. Since $6(7+6 log 2)<67$, this proves the estimate. Taking $a,b$ to be the two means and using the triangle inequality in $L^2 (mu_(X Y))$ proves the last statement.
]

#cor([An estimate along a geodesic],key:"height-interpolate")[
  For $0<=t<=1$ set $M_t=(1-t)X joinP t Y$. Then
  $ &D(M_t)+C((1-t)X,t Y) \
   &quad <=(1-t)D(X)+t D(Y)
      +67((1-t) sd(X)+t sd(Y)). $
]

#proof[
  Apply #xr("height-deviation") to the two dilated filtrations.
]

The error remains bounded on the unit sphere, including sequences with unbounded oscillations. This will allow a variational argument on all finite filtrations at once.

#problems[
#exercise([Why one third?])[
  Explain where the use of the nominal center $N slash 2$ would fail. For a center $c N$ give a condition on the orbit of $c$ under doubling modulo one that allows the proof to work with a different constant.
]

#exercise([A first moment])[
  Show that $sum_j q_j abs(j-j_0)<=3 EE z slash (2m)$. Which part of the dyadic summation would fail if all that were known were first moment bounds?
]

#exercise([Other moments])[
  Prove an analogue of #xr("height-deviation") with a constant depending on $r$ and $S=(EE (abs(u-a)+abs(v-b))^r)^(1/r)$ for any $r>1$. Use $w_k=4^r abs(k)^r$ at $k!=0$.
]
]
