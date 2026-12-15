#import "style.typ": *
#let rel=math.op("rel")
#let sat=math.op("sat")

= The index of a filtered image <ch-indices>

#intro[The discrepancy between a real degree and a local degree is bounded along a ray. It has a limit by concavity. We will express that limit entirely through ordinary integral images, their saturations and chains of rational subspaces. The formula applies to filtrations with continuous weight distributions as well as to finite flags.]

== A finite list of levels <sec-index-flag>

In the integral profile lattice take a decreasing list
$ O=R_0>=R_1>=dots>=R_l, quad P_i=sat(R_i), quad P_(l+1)=0. $
Give these terms strictly increasing real heights $t_0<t_1<dots<t_l$. Define two finite degree lattices by
$ S=sum_(i=0)^l R_i [t_i], quad T=sum_(i=0)^l P_i [t_i]. $
They lie between $O_(t_0)$ and $O_(t_l)$. As in #xr("pure"), $iota$ denotes the total index and $iota_h$ the index seen at precision $h$.

#lem([Successive replacement],key:"finite-index")[
  In $m$ coordinates,
  $ ell(T)=m t_0+sum_(i=1)^l (t_i-t_(i-1))r(P_i). $
  The difference $ell(T)-ell(S)$ is a sum of nonnegative numbers $lambda_i$ for $1<=i<=l$. Writing
  $ B_i=R_i+sum_(0<=j<i) R_j [t_j-t_i], $
  we have
  $ lambda_i=rel(P_i,B_i+P_(i+1)). $
  In particular for $h_i=t_i-t_(i-1)$,
  $ iota_(h_i) (R_i+P_(i+1))<=lambda_i<=iota(R_i+P_(i+1)). $
]

#proof[
  Construct $T$ in order of increasing height. The sum before adding $P_i [t_i]$ is contained in $O_(t_(i-1))$ and contains $P_i [t_(i-1)]$. Its intersection with the new term is exactly that translate by purity of $P_i$. The length gained is $F_(h_i) (P_i)=h_i r(P_i)$.

  To compute the difference, start with $S$ and replace $R_i$ by $P_i$ in *decreasing* order of height. Translate down by $t_i$ when computing the $i$th increment. The current sum becomes $B_i+H_i$ with
  $ H_i=sum_(j>i) P_j [t_j-t_i]. $
  The intersection $H_i sect O$ equals $P_(i+1)$. For $i<l$, indeed,
  $ P_(i+1)<=H_i<=P_(i+1) [t_l-t_i], $
  and purity gives the claim. For $i=l$ it is immediate. Since $B_i<=O$, modularity gives $(B_i+H_i) sect O=B_i+P_(i+1)$. The new term $P_i$ lies in $O$, proving the formula for $lambda_i$ by #xr("rel-profile").

  Finally $R_i<=B_i<=R_i+O_(-h_i)$ and the saturation of $R_i+P_(i+1)$ is $P_i$. The two bounds follow from the definitions of the total and truncated indices.
]

#ex([Why the next saturation occurs])[
  In one row at $p$, take $R_1=R_2=p O$. Both have index one. Nevertheless the first replacement costs zero because $P_2=O$. The shifted $R_2$ already contains the shifted $R_1$. For large gaps the total loss is one, exactly the second replacement. Counting the two indices separately would double the answer.
]

== The index along a chain <sec-chain-index>

Fix an anchored presentation $s=(V,x,beta)$ and a prime $p$. Use the notation
$ R(t)=R_s (t)=sum_i v_i D_(x_i) (t-beta_i), quad
    P(t)=sat(R(t)). $
For a nonempty finite list $A=braces(t_1<dots<t_l)$ put
$ I_p (s;A)=sum_(i=1)^l iota(R(t_i)+P(t_(i+1))), $
with $P(t_(l+1))=0$. Put $I_p (s;emptyset)=0$ and
$ I_p (s)=sup_A I_p (s;A). $

#lem([Refinement],key:"chain-monotone")[
  If $A subset.eq A'$ then $I_p (s;A)<=I_p (s;A')$.
]

#proof[
  For $P>=Q>=T$ and any fixed profile $B$,
  $ rel(P,T+B)=rel(P,Q+B)+rel(Q,T+B). $
  Indeed add $B$ throughout and telescope the nested lengths. A summand at $t_i$ equals $rel(P(t_i),P(t_(i+1))+R(t_i))$. Inserting a new time between these two splits the summand by the displayed identity and replaces $R(t_i)$ in the second term by a smaller profile. This only increases that term. At the right endpoint use $T=0$. At the left endpoint we simply add a nonnegative term.
]

#thm([Exact limiting loss],key:"chain-loss")[
  For every anchored presentation and each prime,
  $ lim_(u arrow.r infinity) (u J(s)-f_p (u s))=I_p (s). $
]

#proof[
  Fix $u>0$ and a lower level $a$. Approximate $Y_(u s)+O_(u a)$ by
  $ S_A=O_(u a)+sum_(t in A) R(t)[u t] $
  for finite subsets $A$ of $(a,infinity)$ ordered by inclusion. Write $T_A$ for the same construction with $P$ in place of $R$. By #xr("sec-reassembly") the first family increases to the indicated lattice, with convergence of degrees. Indeed finite joins exhaust the supremum in the bounded interval at this floor. By #xr("finite-index") the second degrees increase to
  $ u m a+u integral_a^infinity r(R(t)) dif t. $
  These are right-endpoint sums for a decreasing function. Each compact interval can be exhausted by partitions and the positive tail is integrable.

  With $q_u (t)=sigma_(Y_(u s) O) ([u t,infinity))$, it follows that
  $ lim_A (ell(T_A)-ell(S_A))
      =u integral_a^infinity (r(R(t))-q_u (t)) dif t. $
  This expression is nonnegative. As $a$ tends to minus infinity it increases to the full loss $u J(s)-f_p (u s)$ by #xr("degree-slopes") and #xr("generic-ranks"). Each finite loss is at most $I_p (s;A)$ by #xr("finite-index"). This proves the upper bound.

  *The converse with an arbitrary finite sample.* Fix $t_1<dots<t_l$ and $h>0$. Choose $a<t_1-h slash u$. In the preceding approximation restrict to finite sets $A$ containing all these times. This is a cofinal restriction. Write the finer list as $s_1<dots<s_N$ with $s_0=a$. Group indices $j$ according to
  $ t_i<=s_j<t_(i+1), $
  taking $t_(l+1)=infinity$. Ignore the nonnegative increments from times below $t_1$.

  In the group indexed by $i$ all the lower terms, after translation down by $u s_j$, lie in the single profile
  $ B_i'=R(t_i-h slash u)+O_(-h). $
  Indeed a time below $t_i-h slash u$ has shifted to height at most $-h$. At every later time up to $s_j$ the profiles lie in $R(t_i-h slash u)$ and are being shifted downwards. The same bound holds for the current term $R(s_j)$. The formula for the increments in #xr("finite-index") therefore gives
  $ lambda_j>=rel(P(s_j),P(s_(j+1))+B_i'), $
  with the usual zero convention after the last time. Telescope this lower bound over the group, using the identity in #xr("chain-monotone"). The sum is at least
  $ rel(P(t_i),P(t_(i+1))+B_i'). $
  The bound is independent of the refinement. It passes to the limit over $A$ and hence bounds the full loss from below after summing over $i$.

  In this last expression only the band of width $h$ is used. As $u$ tends to infinity, $R(t_i-h slash u)+O_(-h)$ tends to $R(t_i)+O_(-h)$ in that band by left continuity of the generating cuts and contraction by images. The lower limit of the full loss is therefore at least
  $ sum_(i=1)^l iota_h (R(t_i)+P(t_(i+1))). $
  Send $h$ to infinity and then take the supremum over the original finite sample. This gives the reverse bound.
]

The order of the limits is important. A coarse list isolates the jumps we want to test. Finer levels are allowed between them before the dilation tends to infinity. Keeping a fixed precision $h$ during dilation gives uniform control of the contributions from *all* intervening levels, even for a continuous filtration.

== An adelic formula <sec-index-adelic>

#cor([The whole comparison on finite chains],key:"chain-adelic")[
  For every anchored presentation $s$,
  $ sum_p I_p (s)log p
     =lim_(u arrow.r infinity) sum_p (u J(s)-f_p (u s))log p <= C(s). $
  Equivalently, one may impose the same upper bound on every finite common list of levels and every finite set of primes. Once the local cuts, reconstruction and generic rank identities are available, these finite inequalities imply the original adelic bound.
]

#proof[
  Use #xr("degree-convex") and monotone convergence, followed by #xr("chain-loss"). Capacity is constant on these rays. For a finite collection of primes, lists chosen separately can be replaced by their union by #xr("chain-monotone"). Finally the loss at $u=1$ is bounded by its limit for each prime.
]

#ex([The product formula in a chain])[
  Use the two columns $1,q$ of a single row with zero flags, where $q$ is a positive integer. Give $q$ the greater offset. Below the smaller offset we have $R=O$, between the offsets $R=q O$, and above both offsets $R=0$. The chain index is $v_p (q)$, so the sum in #xr("chain-adelic") is $log q$. The only supporting column law puts all its mass on the second column, and the capacity is exactly $log q$.
]

#source[The index of a matrix image is the local quantity used in #raw("M32461.w884184") of project 11. The formula for arbitrary lists above is a way of passing directly from the scalar comparison to such indices. In the next chapter we will compare it with the ordered bound #raw("M32461.w626813").]

#problems[
#exercise([A determinant in stages])[
  For an invertible integer matrix $H$ give its columns distinct positive offsets and add the standard columns at zero. With all flags zero, identify the successive indices as valuations of elementary divisors on successive quotients. Recover $v_p (det H)$ for their sum.
]

#exercise([Approximating the supremum])[
  Show that in #xr("chain-loss") the supremum can be taken over lists of rational levels by first fixing a precision and then using left continuity. Construct a single increasing sequence of finite lists which works at every prime.
]

#exercise([Moving a jump])[
  For two unequal offsets on columns $1,p$ compute the loss as a function of their difference. Show that its limiting value under dilation can jump when the two offsets become equal. Explain why a proof by uniform convergence in the offsets would fail.
]
]
