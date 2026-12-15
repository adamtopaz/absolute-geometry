#import "style.typ": *
#let Hb=math.op("h")
#let selectorgrid()={
  let sz=11.25pt
  let side=8*sz
  let panel(grid,head)=block(width:130pt,height:132pt)[
    #place(top+left,dx:20pt,dy:10pt,rect(width:side,height:side,fill:rgb("#f6f9f8")))
    #for j in range(9) {
      let a=20pt+sz*j
      let b=10pt+sz*j
      let rule2=if calc.rem(j,2)==0 {0.66pt+gray} else {0.36pt+rule}
      if grid or calc.rem(j,2)==0 {
        place(top+left,line(start:(a,10pt),end:(a,100pt),stroke:rule2))
        place(top+left,line(start:(20pt,b),end:(110pt,b),stroke:rule2))
      }
    }
    #for j in range(8) {
      let a=25.625pt+sz*j
      let b=15.625pt+sz*j
      if grid {
        for i in range(8) {
          let x=25.625pt+sz*i
          place(top+left,line(start:(x - 5.625pt,b),end:(x + 5.625pt,b),stroke:0.83pt+green))
          place(top+left,line(start:(x,b - 5.625pt),end:(x,b + 5.625pt),stroke:2.8pt+white))
          place(top+left,line(start:(x,b - 5.625pt),end:(x,b + 5.625pt),stroke:0.83pt+warm))
        }
      } else {
        place(top+left,line(start:(20pt,b),end:(110pt,b),stroke:0.83pt+green))
        place(top+left,line(start:(a,10pt),end:(a,100pt),stroke:0.83pt+warm))
      }
    }
    #if grid {
      for j in range(1,8) {
        for i in range(8) {
          place(top+left,dx:20pt+sz*j - 1.4pt,dy:15.625pt+sz*i - 1.4pt,circle(radius:1.4pt,fill:green))
          place(top+left,dx:25.625pt+sz*i - 1.4pt,dy:10pt+sz*j - 1.4pt,circle(radius:1.4pt,fill:warm))
        }
      }
    }
    #place(top+left,dx:0pt,dy:110pt,box(width:130pt,align(center,text(font:display,size:9.2pt)[#head])))
  ]
  align(center,grid(columns:(auto,auto),gutter:16pt,panel(true,[Pair equal letters at the dots]),panel(false,[Keep the boundary letters])))
}

= A crossing at finite precision <ch-precision>

#intro[The value of two independent letters shared across opposite ends of two perpendicular diameters is the sum of the lengths times the logarithm of the alphabet size. How much of this value remains if the equalities hold only approximately, modulo a large or small integer? We prove an additive bound. At exact congruence the entire value survives, at every prime.]

== The bound <sec-cross-precision>

Let $u$ be the four positions $-e_1,e_1,-e_2,e_2$ in the plane. Write $P_q$ for the product of the two opposite $q$-letter wires, $q>=2$. The entry is one when the two horizontal letters agree and the two vertical letters agree, and zero otherwise. Set $L=log q$. Every array in this format costs at most $4L$ by #xr("wire-box"). The array $P_q$ attains this bound.

Use the binary entropy $Hb(t)=-t log t-(1-t)log(1-t)$ with the continuous endpoint values.

#thm([Two errors at any integral modulus],key:"cross-precision")[
  Suppose $P_q=A+E+B$ with $A$ rational and each entry of $B$ in $d ZZ$ for some integer $d>=2$. Put
  $ b=norm(E)_1, quad R=max(1,norm(A)_1,norm(B)_1). $
  For any $0<rho<1$ with $3 b^(1-rho) R^rho<1$, every modular plane $Phi$ satisfies
  $ 4L-frac(2 sqrt(2) Hb(rho),rho)<=Phi(A;u)<=4L. $
  No bound is required on the denominators of $A$.
]

We give the proof in stages. A fraction $rho$ of the cells in a large square will carry copies of $A$. Specifying where these copies occur costs entropy. The other cells can be bounded by moving all four labels to their center. The proof has to account for the integer error *before* estimating the small error.

#cor([Integral lifts],key:"lift-cross")[
  If an integral array reduces to $P_q$ modulo an integer $d>=2$, its value at $u$ is $4 log q$. More generally, if the reduction of an integral tensor supplies $P_q$ by local linear maps over $ZZ slash d ZZ$ at these four sites, the value of the integral tensor is at least $4 log q$.
]

#proof[
  Set $E=0$ in #xr("cross-precision") and let $rho$ increase to one. For the second assertion lift all the local matrices to integral ones and apply the first assertion to their output.
]

#cor([An error independent of alphabet size],key:"power-cross")[
  Let $D$ be rational, $K>=0$, and suppose
  $ P_q slash 2 approx_(q^(-6)) D, quad norm(D)_infinity<=q^K. $
  Then for every modular plane
  $ Phi(D;u)>=4 log q-2 sqrt(2)(1+log(4(K+8))). $
]

#proof[
  For $q<4$ the bound is trivial. Otherwise use $A=2D$, $B$ twice the integral correction. There are $q^4$ entries so $b<=2 q^(-2)$ and $R<=q^(K+6)$. Take $rho=1 slash (4(K+8))$. Since $3<=q$ and $2<=q^(1 slash 2)$,
  $ 3 b^(1-rho) R^rho <= q^(-1 slash 2+rho (K+15 slash 2))<1. $
  Rational scalar multiplication preserves the value. Use $Hb(rho) slash rho<=1+log(1 slash rho)$.
]

== Repetitions inside a square <sec-grid-count>

Use the sites of #xr("mesh-motion"), including all four outer marks. Write $c=2m$ for the number of coarse rows in $[-1,1]^2$, so $g=c h$ is the number of fine rows. Temporarily fix $m$ and a corresponding $gamma>0$ from that theorem. Choose an integer $M$ with $M gamma>=8c$.

Define an integral target $S$ on these sites.
+ For each coarse row take one $q$-letter wire joining the boundary vertices at its lower coordinate. For each coarse column take one joining the boundary vertices at its left coordinate.
+ In addition take $M$ copies of the two opposite wires on the outer marks.

In the model plane the value of $S$ is $(4c+32M)L$. A grid of $g^2$ copies of $P_q$ supplies the inner part of $S^h$. Contract at every common midpoint by pairing equal letters. A choice at the left end propagates uniquely along the row and similarly on the columns. The only output constraints are the equalities of the two ends. Move the boundary positions to their rounded vertices as in #xr("mesh-motion") and reindex. Each coarse wire occurs $h$ times. The diagram shows the contractions before this grouping.

#selectorgrid()

Take $k$ copies of such a grid together, including the outer factors for $S^(h k)$. Call this a block. With $l$ blocks we have $S^(n')$ where we use the notation
$ n'=h k l, quad T=l k g^2 $
for the power and the total number of individual crossings. Thus $T slash n'=c^2 h$. This ratio can be made arbitrarily large while the target $S$ stays fixed.

#lem([Removing errors],key:"grid-count")[
  Assume the strict inequality of #xr("cross-precision"). For some $a>0$ independent of $h,k,l$, and every real $theta$, the tensor $theta S^(n')$ is approximated modulo one to error at most $2 exp(-a T)$ by a scalar times a sum of contractions of words in $A,E,B$. Every retained word has at least $ceil(rho T)$ occurrences of $A$. One can group this sum into at most
  $ (k+1)^(3g^2 l) $
  products of $l$ tensors from a finite list depending on $h,k$ and the fixed data.
]

#proof[
  Take $delta>0$ with $rho+delta<1$ so small that
  $ beta=3 b^(1-rho-delta) R^(rho+delta)<1. $
  Reduce $theta$ modulo one and round down to a fraction with denominator $d^ceil(delta T)$. The target has entries zero or one, hence the rounding error is at most $d^(-delta T)$.

  Expand $P_q=A+E+B$ in all crossings. Discard together all terms with at least $ceil(delta T)$ occurrences of $B$. For each fixed set of these occurrences, summation at the other slots gives $P_q-B$, which is integral. The whole discarded contribution is therefore integral after multiplication by the rounded scalar. Individual expanded terms need not be integral.

  Among the rest discard terms with fewer than $ceil(rho T)$ copies of $A$. Such a term has more than $(1-rho-delta)T$ copies of $E$. At a fixed boundary the sum of absolute values in a contraction is at most the product of the local $ell^1$ norms. Each assignment of internal letters selects a distinct tuple of local entries. The outer factors contribute at most one. Since $b<1$ and $R>=1$, summing over at most $3^T$ words costs at most $beta^T$, including the case $b=0$. Choose $a>0$ with $exp(-a)>=max(d^(-delta),beta)$.

  Finally record the three counts in each fine cell of each block, counting its $k$ copies. Both selection conditions depend only on these counts. For fixed counts one sums over the permitted orders independently at each cell and then contracts, by multilinearity. The groups factor over the $l$ blocks, and the asserted count follows.
]
== The entropy of the retained copies <sec-retained>

Let $F$ be any ordinary spectral value on $Lambda$, and use the notation $sigma(F)$ of #xr("sec-wire-tests"). Set
$ V_A (F)=max_z F(A;z+u) $
where $z$ runs over the lower left corners of all coarse cells. All four positions $z+u_i$ belong to $Lambda$. On the model plane this number equals $Phi(A;u)$ by translation invariance. The translation argument of #xr("flat-choice") uses only convexity and transport and applies to every plane, without a homogeneity hypothesis.

#lem([Cost per group],key:"grid-bound")[
  Let $U$ be a product obtained by fixing counts as in #xr("grid-count"), and let $r=ceil(rho T) slash T$. For an absolute constant $C_0$, every ordinary spectral value satisfies
  $ frac(F(U),n') <= r c V_A (F) + sigma(F) cal(B)(r), $
  where
  $ cal(B)(r) = (4c(1-r)+32M+C_0 c slash m)L +2 sqrt(2)c Hb(r). $
]

#proof[
  We may assume $U!=0$. Normalize first by $sigma(F)=1$, using #xr("sec-wire-tests"). If this ratio was zero all costs were zero. Use #xr("spectral-geodesic") on the metric quotient so we may interpolate. Divide into two cases according to the sum $Delta$ of marked diagonals.

  *Short diagonals.* If $Delta<=32-gamma$, each block of the inner output has $4g k$ boundary indices with $q$ letters. Their distances from the origin are at most $sqrt(2)$ by normalization. Thus, per unit of $n'$, the entire value including the marks is at most
  $ (4 sqrt(2)c + M(32-gamma))L <=32 M L. $
  This proves the estimate in this case.

  *Nearly maximal diagonals.* Among the cells in all blocks allocate in total $ceil(rho T)$ copies of $A$, never more at a cell than its prescribed count of $A$. This is possible by #xr("grid-count"). Denote by $mu$ the allocation at a particular cell in a particular block. First place its four output indices at the points $f(x_(a u))$ of #xr("mesh-motion"), for each of its $k$ copies.

  In the local sum of words, specify which of the $k$ positions are the first $mu$ occurrences of $A$ in the natural order. There are at most $binom(k,mu)$ possibilities. For each possibility these $mu$ copies factor out after a common reordering at the four sites. All remaining orders together give one array with $k-mu$ copies of the alphabet at each site. By moving these remaining indices from $f(x_a)$, at distance at most $t=1 slash g$ from each side midpoint, we bound their value by $4t(k-mu)L$. This bound holds for the entire remaining array, regardless of the number of its summands.

  For one allocated copy move from $f(x_a)$ simultaneously toward the four fixed sites $c_(a u)$ to fraction $t$. By #xr("coupled-move") its value there is at most $t V_A (F)$. Moving to the actual midpoints costs at most $L e_a$ where
  $ e_a=sum_u d([f(x_a),i(c_(a u))]_t,f(x_(a u))). $
  For the common label on the four sites, apply the same argument to a binary diagonal and divide by $log 2$. The tour of the four fixed sites has length at most $4 sqrt(2)$ by normalization. Hence #xr("label-tour") bounds the cost of the midpoint label per nat by $2 sqrt(2)t+e_a$. By #xr("spectral-subset") the full local sum has value at most
  $ mu t V_A (F)+4t(k-mu)L+mu L e_a+(2 sqrt(2)t+e_a)log binom(k,mu). $

  The contractions along the internal edges are local operations since adjacent midpoints coincide. Rounding the boundary positions costs at most $8g k L slash m$ per block. By #xr("mesh-motion") the sum of the terms $(mu L+log binom(k,mu))e_a$ over a block is $O(k g L slash m)$ since $log binom(k,mu)<=k log 2<=k L$. After adding across all blocks and dividing by $n'$, the combined movement cost is at most $C_0 c L slash m$.

  Finally $log binom(k,mu)<=k Hb(mu slash k)$ by the binomial theorem at success probability $mu slash k$. The mean of $mu slash k$ over all cells and blocks is $r$, so concavity gives
  $ sum 2 sqrt(2)t log binom(k,mu)<=2 sqrt(2)t T Hb(r)=2 sqrt(2)c n' Hb(r). $
  The other local costs sum to $r c n' V_A (F)+4c(1-r)n' L$. The marked diagonals add at most $32M n' L$. This proves the estimate and we undo the normalization.
]

The entropy appears here in its ordinary meaning, the logarithmic number of choices of a subset of a prescribed size. The fraction of those choices paid at a given location depends on geometry. It is governed by a tour of the four sites in cyclic order.

== Passing to the modular plane <sec-precision-transfer>

#proof(what:[Conclusion of the proof of #xr("cross-precision")])[
  Keep $m,gamma,M$ fixed. We verify #xr("product-test") for $S$ and the function
  $ V(F)=rho c V_A (F)+sigma(F) cal(B)(rho). $
  This is a sum of two finite maxima as allowed in #xr("sec-max-transfer"). The tensor $A$ is nonzero, since otherwise at a nonzero entry of the target the distance to $d ZZ$ would be at least one, whereas $b<1$.

  Given $eta>0$ and $C>=1$, choose $h$ so large that $a c^2 h>2C$ in #xr("grid-count"). Now $g=c h$ is fixed. Choose $k$ sufficiently large that
  $ 3g^2 log(k+1)<eta h k slash 2. $
  For each large $n$ take $l=ceil(n slash (h k))$. Then $n<=n'<n+h k$. The approximation of #xr("grid-count") has error at most $2 exp(-2C n)$ and the number of groups is at most $exp(eta n)$ for large $n$. Project the extra copies of $S$ at fixed nonzero entries. These entries equal one, so the target becomes $theta S^n$. The projection, including the reindexing, is integral with entries zero or one.

  With $h,k$ fixed, the individual block tensors form a fixed finite list. Each is rational, since $E=P_q-A-B$ is rational. Drop zero terms. Each group uses $l=O(n)$ factors. By #xr("grid-bound") its cost before projection is bounded by $n V(F)+o(n)$ uniformly over normalized ordinary spectral values. Indeed $n' slash n$ tends to one, $r$ tends to $rho$, the entropy is continuous and all the finitely many evaluations in the maxima are bounded on this spectrum.

  Apply #xr("product-transfer") and #xr("hom-transfer") to the given modular plane on this finite set. As $sigma(Phi)=1$, we obtain
  $ (4c+32M)L<=rho c Phi(A;u)+cal(B)(rho). $
  The terms $32M L$ cancel exactly. After division by $c$ the only movement error left is $C_0 L slash m$. Now let $m$ tend to infinity, keeping $q,A,E,B,rho$ fixed. This proves
  $ 4rho L<=rho Phi(A;u)+2 sqrt(2) Hb(rho), $
  as claimed.
]

#memo([Order of the limits])[
  The fine mesh depends on the requested accuracy. The repetitions inside each block depend on that mesh and the allowed number of terms. Both are fixed while the power tends to infinity. The common choice in #xr("selector") is then amortized for a fixed outer square. Only after transfer do we refine the coarse mesh. In particular the growing number of auxiliary sites has left no coefficient multiplying the final entropy term.
]

== A numerical consequence for the four sides <sec-four-sides>

#cor([An exponential lower bound],key:"quant-cycle")[
  Assume a modular plane exists. Use the side terms of #xr("sec-four-cycle") and set $q=2^N$ with $N>=1$. If $J$ terms give $X_N slash 2$ modulo one with entrywise error at most $q^(-6)$, then
  $ J>=frac(1,44 exp(1)) q^(sqrt(2)-1). $
  The same bound holds with target $2^(-6N) X_N$ and error $2^(-12N)$.
]

#proof[
  The latter comparison reduces to the first by multiplying by $2^(6N-1)$. Each coefficient that becomes integral can be discarded modulo one. The others are still allowed dyadic coefficients.

  In the first comparison, suppose $J<=q$ since otherwise there is nothing to prove. A single side term has absolute entries at most $q^2$. Indeed its two horizontal and two vertical letters have $2^(2p) 2^(2(N-p))=q^2$ joint choices. The sum $D$ is therefore bounded by $q^3$. Rotate the labeling to place the four sites in cyclic order at $u$, matching the crossed pairs. Each side has length $sqrt(2)$ and the total cost of any side product is $2 sqrt(2)log q$. The coefficient for a common label is $2 sqrt(2)$ by #xr("half-perimeter"). As $D$ cannot vanish, #xr("spectral-subset") and #xr("power-cross") give
  $ 4 log q-2 sqrt(2)(1+log 44)
    <=Phi(D)<=2 sqrt(2)(log q+log J). $
  Rearranging proves the assertion.
]

Thus every $delta<sqrt(2)-1$ with $delta>0$ works eventually in #xr("four-cycle") with $C=6$, under the plane existence input. This does not give a proof of existence, since we used the full plane to evaluate the final bound.

#source[Project 11, #raw("P/M20778.w296995"), gives the bound $(4-epsilon)log q$ for sufficiently large $q$ at fixed $K,epsilon$. See also Rodgers, #link("https://doi.org/10.5281/zenodo.25220760")[_An arithmetic system of measured subspaces_], Proposition 4.6. The proof here keeps the entropy of the selected subset and uses #xr("product-transfer") to remove the cost of the number of placements at fixed $q$. The bound with variable $K$ and the integral-modulus formulation are deductions in this text.]

#problems[
#exercise([An asymmetric budget])[
  Show that $3$ in #xr("cross-precision") may be avoided by estimating the sum of word norms with a variable $z>=1$ marking the occurrences of $E$. Prove that a sufficient condition is
  $ inf_(z>=1) frac(z b+norm(A)_1+norm(B)_1,z^(1-rho))<1. $
]
#exercise([Loss of precision])[
  Suppose the error in #xr("power-cross") is $q^(-4-alpha)$ for a fixed $alpha>0$. Find an explicit substitute for the additive constant, uniform in $q$. Check separately the small alphabets for which your choice of $rho$ fails.
]
]
