#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= An ordered comparison of places <ch-ordered>

#intro[Add the columns of an integer matrix one at a time to a direct sum of rational cuts. At each step the new direction may have a positive index in its saturation. Can one pay for the sum of these indices at every prime with the same real quantity? The answer uses the entropy of a row law whose column sums are prescribed by successive rational ranks.]

== A prescribed sequence of images <sec-ordered>

In $m$ rows choose one rational generating cut $U_j=U(x_j,a_j)$ per row. Let $V$ be an integer matrix with columns $v_1,dots,v_n$. Define rational subspaces
$ S_0=⊕_j U_j, quad S_i=S_(i-1)+v_i W quad (1<=i<=n). $
Assume $S_n=W^m$. We allow zero successive increments. Write $P_p$ for #xr("comparison-cuts") at a prime $p$. Define
$ L_(p,i)=rel(P_p (S_i),P_p (S_(i-1))+v_i O). $
The larger profile is the saturation of the smaller one. Thus $L_(p,i)$ is the index of the new integral sum. If $S_i=S_(i-1)$ the index is zero.

Use the augmented matrix $M=[I ∣ V]$ and the column demands
$ d_j=r_QQ (U_j) quad (1<=j<=m), $
$ d_(m+i)=r_QQ (S_i)-r_QQ (S_(i-1)) quad (1<=i<=n). $
They add to $m$. Recall that a row law $w in W_M$ gives each row a probability distribution on its nonzero entries. Write $c(w)$ for the column sums.

#thm([Ordered index inequality],key:"ordered-index")[
  There is one row law $w in W_M$ with $c(w)=d$ such that
  $ sum_p log p sum_(i=1)^n L_(p,i)
      <= sum_(j,l:w_(j l)>0) w_(j l)log frac(abs(M_(j l)),w_(j l)). $
]

#ex([A single new column])[
  In one row let $U$ have rank $a$, and let the new column be $q!=0$. The unique row law has masses $a,1-a$. The right side is
  $ -a log a-(1-a)log(1-a)+(1-a)log abs(q). $
  The local index of $P_p (U)+q O$ in $O$ is $(1-a)v_p (q)$ by purity. Here the entropy is exactly the unused part of the bound.
]

== Separating the columns by their offsets <sec-ordered-offsets>

For $lambda>0$ take the anchored presentation $s_lambda$ on $M$ with standard columns labeled by $lambda x_j$ at offsets $-lambda a_j$. Give column $v_i$ the zero flag at the fixed offset $t_i=-i$. At level $t$ the standard columns generate the rational space
$ S_0^lambda (t)=⊕_j U(x_j,a_j+t slash lambda). $
Define $S_i^lambda (t)$ by adding the first $i$ columns as before. At $t=t_i$ the whole cut is $S_i^lambda (t_i)$. The sign of the offsets places the moving thresholds on the left of their prescribed limits. Hence, for every fixed $t<=0$,
$ S_i^lambda (t) arrow.r S_i quad (lambda arrow.r infinity) $
in rank distance. This uses left continuity and contraction of adjoining a fixed subspace.

#lem([The local lower bound],key:"ordered-local")[
  For every prime $p$,
  $ liminf_(lambda arrow.r infinity) I_p (s_lambda)>=sum_(i=1)^n L_(p,i). $
]

#proof[
  Sample the levels $t_n<dots<t_1$ in #xr("chain-loss"). At level $t_i$ the integral sum lies in
  $ P_p (S_(i-1)^lambda (t_i))+v_i O. $
  The next higher sampled saturation is contained in $P_p (S_(i-1)^lambda (t_i))$ because the standard cuts decrease with height and column $i$ has disappeared. For $i=1$ the next term is zero, so the containment holds as well. The current saturation is $P_p (S_i^lambda (t_i))$. By the definition of the chain index, the contribution at this level is at least
  $ rel(P_p (S_i^lambda (t_i)), P_p (S_(i-1)^lambda (t_i))+v_i O). $

  Compute this last length first after adjoining $O_(-h)$ to both arguments for fixed $h>0$. It converges to the corresponding length for $S_i,S_(i-1)$, by #xr("defect-distance") and #xr("comparison-cuts"). Taking the lower limit of the full lengths gives at least these truncated limits. Let $h$ increase to infinity and sum over the finitely many columns.
]

#lem([The limiting column law],key:"ordered-demand")[
  Every choice of supporting vector of the rational degree at the offsets of $s_lambda$ tends to $d$ as $lambda$ tends to infinity.
]

#proof[
  Write $h^lambda$ for a supporting vector. Increase just the offset of $v_i$ by $1 slash 2$. Its component of $h^lambda$ is at most twice the resulting increase in degree. In the interval traversed by this change no other new column enters or leaves. The bound is
  $ h^lambda_(m+i) <=
      2 integral_(t_i)^(t_i+1 slash 2)
      (r_QQ (S_i^lambda (t))-r_QQ (S_(i-1)^lambda (t))) dif t. $
  Bounded convergence gives an upper limit at most $d_(m+i)$.

  For the $j$th standard column increase its offset by one. At $t<=t_n$ all the columns of $V$ are already active, and $S_0^lambda (t)$ contains $S_0$. The cut is therefore full even before the increase. Above $t_n$ the rank change is at most the increase in the rank of this one cut. If $q_j (t)=r_QQ (U(x_j,a_j+t slash lambda))$, we obtain
  $ h_j^lambda <= integral_(t_n)^infinity (q_j (t-1)-q_j (t)) dif t
     =integral_(t_n-1)^(t_n) q_j (t) dif t. $
  The upper limit is at most $d_j$, again by left continuity. All the components add to $m$ by #xr("J-convex"), and the target demands also add to $m$. Hence each upper bound is attained in the limit. If $n=0$ the initial space is already full and the result follows from the identity matrix formula.
]

#proof(what:[Proof of #xr("ordered-index")])[
  For each $s_lambda$ choose a capacity-maximizing row law by #xr("capacity-dual"). Its column sums form a supporting vector. Pass to a convergent subsequence as $lambda$ tends to infinity. By #xr("ordered-demand") the limiting law $w$ has $c(w)=d$. The entropy objective $A_M$ is continuous on the product of row simplices. By #xr("ordered-local") and #xr("chain-adelic") the required bound follows first over every finite set of primes, with the *same* law. Take the supremum over those sets.
]

#source[For the row law and the entropy expression compare project 11, #raw("M64137.w492976") and #raw("M64137.w082968"). The ordered comparison is the field #raw("w626813") of #raw("M32461.v746865"). Our proof so far treats generating cuts of nonnegative observation flags. The signed version requires extending the allowed labels.]

== A second consequence for matrix images <sec-image-height>

Define the height of a nonempty list of rows of an integer matrix $H$ by
$ b(H)=sum_i log(1+sum_j abs(H_(i j))). $
For a matrix with no rows put $b(H)=0$. The height is deliberately insensitive to the number or complexity of the samples on which its columns are used.

#prop([A uniform bound on integral images],key:"box-height")[
  For any direct sum $D=⊕_i U(x_i,a_i)$ of generating cuts and any integral matrix $H$ on that sum,
  $ sum_p log p thin iota(H P_p (D)) <= b(H). $
]

#proof[
  Give column $H_i$ its label $x_i$ at offset $-a_i$. Add the standard columns with zero flags and offset $-1$. In #xr("chain-adelic") sample only level zero. The standard columns are inactive and the chain index is exactly the displayed local index. Taking zero logarithmic radii in #xr("capacity") gives the stated bound including the contribution of the anchors.
]

This argument does not require that the rational image fill the target. When it does, the ordered comparison can give sharper bounds because it prescribes the real allocation of all the rank increments.

#problems[
#exercise([Two identical columns])[
  In one row with an initial cut of rank $a<1$, take two nonzero columns $b,c$. Compare the ordered bounds in both orders with the index of the simultaneous integral sum. Identify the role of $gcd(b,c)$.
]

#exercise([Cost of an unused entry])[
  If a nonstandard column has zero prescribed demand, show that every feasible row law gives zero weight to all its entries. Deduce that a rationally redundant column introduces no cost at its step.
]

#exercise([Failure of a right limit])[
  In the proof of #xr("ordered-demand") take a zero flag with threshold zero. Calculate the effect on its limiting demand of putting the new column at a positive offset in a single row.
]
]
