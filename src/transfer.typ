#import "style.typ": *

= Sharing the choice of a construction <ch-transfer>

#intro[Consider two ways to supply a tensor. Taking their direct sum costs a little more than taking the larger of their two values. But if the choice is made once for a whole block of copies, the extra cost per copy tends to zero. We turn this observation into a transfer theorem. It will allow the size of an auxiliary mesh to grow without leaving a charge for its number of sites.]

== A maximum of linear bounds <sec-max-transfer>

Use a fixed finite set $I$ of at least two sites. In this chapter $F=log phi$ on nonzero tensors, so $g(I)=1$. We call these the normalized values, without imposing any Euclidean normalization on the distances yet.

Take a fixed finite list of nonzero integral tensors $R_i$ on $I$. For nonnegative real $c_j,a_(j i)$ define
$ V(F)=max_(1<=j<=s) (c_j+sum_i a_(j i) F(R_i)). $
Rational $R_i$ can be included by choosing integral representatives. A sum of such maxima is again of this form by taking all simultaneous choices.

#lem([One choice per block],key:"selector")[
  For every $d>=1$ integral there is a nonzero integral tensor $Q_d$ on $I$ with
  $ d V(F)<=F(Q_d)<=d V(F)+C $
  at every normalized spectral value. The constant $C$ depends only on the finite data.
]

#proof[
  Take the direct sum over $j$ of
  $ Delta_I (ceil(exp(d c_j))) product_i R_i^ceil(d a_(j i)). $
  Projecting to a block gives the lower bound. For the upper bound the total rounding loss within a block is at most $log 2+sum_i log rankop(R_i)$, and the direct sum adds at most $log s$.
]

If one used $Q_1^d$ instead, the choices could be made independently for all $d$ copies. The discrepancy can be as large as $d log s$ even with no rounding. The special feature of $Q_d$ is the common block label.

== Replacing a whole product <sec-many-types>

Write $U(m)=product_(i=1)^r U_i^(m_i)$ for nonzero rational tensors from a finite list, with $m_i$ nonnegative integers. Exact rational restriction puts no bound on denominators. We will therefore extract a fixed list of exact operations before letting their number of repetitions increase.

#lem([Uniform exact replacement],key:"uniform-replacement")[
  Fix a nonzero integral $Q$, a finite list as above, $B>=1$ and $epsilon>0$. For all sufficiently large integers $l$, suppose
  $ sum_i m_i<=B l, quad F(U(m))<=l F(Q) $
  for every normalized spectral value. Then $U(m)$ is a sum of at most $exp(epsilon l)$ scalar multiples of integer restrictions of $Q^l$ with matrix entries bounded by $exp(O(l))$ uniformly in $m$.
]

#proof[
  Choose a large integer $p$ independently of $l$. Put $b_i=floor(p m_i slash l)$. By nonnegativity of logarithmic values,
  $ F(U(b))<=frac(p,l) F(U(m))<=p F(Q). $
  There are only finitely many $b$ with $sum b_i<=B p$. For each satisfying this bound on values, #xr("tensor-dual") supplies an integer $t_b>=1$ and a fixed restriction of $U(b)^(t_b)$ from at most $exp(epsilon p t_b slash 3)$ copies of $Q^(p t_b)$. Clear denominators on each summand, retaining the scalar outside.

  Use $floor(l slash (p t_b))$ such blocks. Every leftover multiplicity is nonnegative and at most
  $ l slash p + t_b b_i. $
  Expand the leftovers in pure tensors. If $R$ bounds the ordinary ranks of the $U_i$, this introduces a factor at most $R^(r l slash p+O(1))$. Take $p$ large enough that $r log R slash p<epsilon slash 3$. The bounded part, which may depend on that choice of $p$, is absorbed for large $l$. Obtain the necessary units and any pure factors by fixing nonzero coordinates of spare input factors or by tensoring the output maps with fixed vectors. The maps on each summand are products of a fixed finite collection of integer matrices, up to permutations. This gives the height assertion.
]

The rounding here is deliberately downwards. The resulting product remains below its budget at every spectral point at once. The small discarded portion is the only part for which we use the crude expansion in pure tensors.

== A transfer theorem <sec-transfer-test>

Let $S$ be nonzero integral. Consider the following approximation condition for the function $V$.

#defn([Approximation with a bound on each product],key:"product-test")[
  For every $eta>0$ and $C>=1$ there is a finite list of nonzero rational tensors $U_i$ and a constant $B>=1$. For every sufficiently large $n$ and all real $theta$ there are at most $exp(eta n)$ terms such that
  $ theta S^n approx_(exp(-C n)) sum_j lambda_j L_j (U(m(j))). $
  The $lambda_j$ are arbitrary real scalars. Each $L_j$ is a product of integer local matrices of magnitude at most $exp(B n)$. Each vector of multiplicities has sum at most $B n$ and satisfies
  $ F(U(m(j)))<=n (V(F)+eta) $
  at every normalized spectral value, with no modularity assumption on the value.
]

The last test concerns the entire product in a term. Different factors can make different contributions. The finite list must be fixed before $n$ tends to infinity. A tensor of immense but fixed dimension at this stage is allowed.

#thm([Transfer to modular values],key:"product-transfer")[
  #xr("product-test") holds if and only if $F(S)<=V(F)$ at every normalized modular spectral value.
]

#proof[
  *From a construction to a bound.* For fixed $d$, take $Q=Q_d Delta_I (2)$ from #xr("selector"). We claim that $S^d ≼_M Q$. Test at power $l$ with rates $alpha>0$, $c>=1$. Use #xr("product-test") at $n=d l$, with $C>=2c$ and
  $ d eta< min(alpha slash 4,log 2). $
  Every product in the sum then has $F$-value at most $l F(Q)$ simultaneously at all ordinary spectral points. Apply #xr("uniform-replacement") to the resulting fixed list with multiplicity bound $B d$ and $epsilon=alpha slash 4$. The number of terms is now at most $exp(alpha l slash 2)$. Composing the integer maps still gives integer entries of size $exp(O(l))$, since even the intermediate dimensions are at most exponential in $l$. The external coefficients may be arbitrary. Use #xr("sign-digits") to finish the test. At a modular point we obtain
  $ d F(S)<=F(Q)<=d V(F)+O(1). $
  Let $d$ tend to infinity. No constant from the replacements has to be uniform in $d$.

  *From a bound to a construction.* If $F(S)<=V(F)$ for the modular values, #xr("tensor-dual") gives $S^d ≼_M Q_d$ for every $d$. Choose $d$ so the upper error per copy in #xr("selector") is less than $eta slash 2$. Write $n=d l+r$, $0<=r<d$. Apply the sign test at power $l$ and tensor with $S^r$. The latter is integral and its norm is bounded for fixed $d$, so an increased inner rate, say $3C d$, suffices. The list consists just of $Q_d,S$. Its product $Q_d^l S^r$ has value at most $n(V(F)+eta)$ for large $n$ since $F(S)<=log rankop(S)$ for every ordinary point. The copy rate can be taken $eta d slash 2$. This proves the condition.
]

#cor([Bounds without a common scale],key:"hom-transfer")[
  If all $c_j=0$, the estimate in #xr("product-transfer") holds for every positive rescaling of a modular point. In verifying the product bound in #xr("product-test"), an error $o(n)$ uniform on normalized ordinary values suffices.
]

#proof[
  The desired bound is homogeneous, and the fixed allowance $eta n$ absorbs the uniform error. At scale zero it holds trivially.
]

== A family of distance comparisons <sec-wire-tests>

For the finite set $Lambda$ of #xr("sec-marker-setup"), let $E$ be the set of unordered distinct pairs other than the two marked diagonals. Put
$ sigma(F)=max_(u v in E) frac(d_F (u,v),norm(u-v)). $
This is a maximum of the allowed kind, using $R_i=W_(u v) (2)$ and coefficient $1 slash (norm(u-v)log 2)$. The graph with edge set $E$ is connected, so $sigma(F)=0$ forces all values to vanish by #xr("wire-box"). Otherwise dividing by $sigma(F)$ gives precisely the distance bounds of #xr("sec-marker-setup"). On the model plane this maximum is one. The two meanings of normalization thus agree after an explicit change of scale.

For instance a product estimate of the form
$ F(U(m))<=n (a max_b F(T_b)+b_0 sigma(F))+o(n) $
with a finite set of placements $T_b$ and $a,b_0>=0$ is enough for transfer. The resulting estimate on the model plane has no term for the cardinality of the set of placements or the number of pairs in $E$. Indeed those costs were paid once in #xr("selector") and disappeared on division by $d$.

#source[The fixed block principle is related to #xr("block-restrict") and to the comparison used in project 11, #raw("P/M20778.lean"). The formulation here permits a maximum of finitely many real linear costs, rounded on arbitrarily large blocks. This will allow an additive bound at fixed alphabet size.]

#problems[
#exercise([Rounding up or down])[
  In #xr("uniform-replacement") give an example where rounding the multiplicities upwards violates the spectral inequality, even for matrices. Explain why rounding upwards is useful in #xr("selector").
]
#exercise([Continuous costs])[
  Fix finitely many tensors $R_i$. Show that the implication from the approximation condition to the modular bound also holds if $V$ is a uniform limit of the functions allowed in #xr("sec-max-transfer"). Apply this to the Euclidean norm of $(F(R_i))_i$.
]
]
