#import "style.typ": *

= A uniform Liouville inequality <ch-liouville>

#intro[Liouville's elementary argument compares an archimedean size with the product of divisibilities forced at finite places. Here the two numbers are a tensor's cost and the cost of its representatives modulo prime powers. The moduli may be chosen after the required precision has been fixed. This order of quantifiers will let us pass from individual tensors to families of growing dimension.]

== Testing a neighborhood <sec-liouville>

Assume the existence of a modular plane as in #xr("sec-plane-existence"). Use the compact family $K$ of homogeneous modular planes of #xr("flat-choice"). Fix $Phi in K$. For a finite list $cal(L)$ of rational tensors placed in the closed unit disk and a number $delta>0$ write
$ K_0=\{Psi in K: Psi(R)<=Phi(R)+delta " for all " R in cal(L)\}. $
This is a closed neighborhood, since all its tests hold strictly at $Phi$. We ask for a lower bound on a tensor throughout this neighborhood. The tensor itself can vary.

#thm([Uniform inequality for scalar multiples],key:"liouville")[
  Given $Phi,cal(L),delta$ as above and $kappa>0$, there is a constant $C>=1$ with the following property. Let $T$ be any nonzero integral tensor placed in the unit disk. Let $N>=1$ bound the logarithmic size of a box containing its support. Suppose
  $ v<=Psi(T) quad "for every" Psi in K_0. $
  If $T$ admits the rates $(s,a,C N)$ of #xr("multipliers") for $Phi$, then
  $ v <= s + 16 sqrt(2) a + kappa N. $
]

The proof is an application of #xr("marked-transfer"). To use it we need a single auxiliary tensor on finitely many sites. It will depend on $T$ but its logarithmic size and the height of its entries must have bounds independent of the dimensions and coefficients of $T$ once $N$ is fixed.

== Encoding the tests <sec-price-test>

Choose $xi>0$ so small that $3 xi<=kappa$ and $xi N(R)<=delta slash 2$ for all nonzero tests, using their ambient boxes. Omit zero tests. Take a finite $xi$-net of the disk with centers in the disk, add *all* the positions of the tests and the four marked points, and call the resulting set $Lambda$. Move every position of $T$ to a net point within $xi$ and group legs there. Restrict to the support box first. Write $T_0$ for this tensor on $Lambda$. Then $N(T_0)<=N$. Group the tests on $Lambda$ without moving them and clear denominators. Include the unit among them. Denote these integral tensors by $R_i$ and their values at $Phi$ by $f_i$.

Choose $gamma>0$ using #xr("plane-bridge") with error $xi$. Evaluate an arbitrary modular spectral value $F$ on $Lambda$, rescaled so that $sigma(F)=1$ as in #xr("sec-wire-tests"). Write $Delta_F$ for the sum of the two marked diagonals. Its upper bound is $32$.

#lem([Three possibilities],key:"price-test")[
  At least one of the following inequalities holds.
  + $Delta_F<=32-gamma$.
  + $F(R_i)>=f_i+delta slash 2$ for some $i$.
  + $F(T_0)>=v_0$, where $v_0=max(0,v-2 xi N)$.
]

#proof[
  If the first inequality fails, take a modular geodesic extension and apply #xr("plane-bridge"). There is a single $Psi in K$ with
  $ Psi(R_i)<=F(R_i)+xi N(R_i), quad Psi(T_0)<=F(T_0)+xi N. $
  The scaled integral tests have the same format as the original ones after grouping. Failure of the second inequality implies $Psi in K_0$. Thus
  $ v<=Psi(T)<=Psi(T_0)+xi N<=F(T_0)+2 xi N. $
  Use nonnegativity as well.
]

#lem([An auxiliary integral tensor],key:"price-aux")[
  There are constants $B>=1$ and $D>=0$ depending only on the fixed neighborhood, plane and $xi$ such that for every integer $p>=1$ there exist an integer $w>=2$ and a nonzero integral $U$ on $Lambda$ with
  $ P_w^* ≼_M T_0^p U, \
    max(N(T_0^p),N(U),h(U),log w)<=B p N, \
    Phi(U)<=32 log w-p v_0+D. $
]

#proof[
  We have $0<=v_0<=N$ since $Phi in K_0$ and $Phi(T)<=N$ by #xr("wire-box"). Choose once and for all $t>=1$ with
  $ gamma t>=1, quad 32t-1>=(1+2 slash delta)max_i f_i. $
  Set
  $ w=ceil(exp(t p N)), quad l=log w, quad
    k=ceil(2p N slash delta), quad M=32l-p v_0. $
  Then $M>=k f_i$ for every $i$. For each pair $e$ in $E$ of #xr("sec-wire-tests") let $l_e>0$ be its Euclidean length. Take the following direct sum on all sites of $Lambda$.
  $ U=⨁_(i,e) R_i^k W_e (ceil(exp((M-k f_i) slash l_e))). $

  At $Phi$ every block costs at most $M+max_e l_e$. The finite number of summands adds a fixed cost, giving the last bound. The constants in the size estimate are also uniform. At any site the dimension of a block is bounded by
  $ (max_i exp(N(R_i)))^k exp(M slash min_e l_e+1). $
  The direct sum multiplies this bound by at most the fixed number of blocks. The entries are bounded by $exp(k max_i h(R_i))$. Since $l<=(t+1)p N$ and $k<=(1+2 slash delta)p N$, a fixed $B$ works.

  For a normalized $F$ choose an edge attaining $sigma(F)=1$. Selecting the corresponding block gives
  $ F(U)>=M+k(F(R_i)-f_i) quad "for every" i. $
  In particular $F(U)>=M$ by the unit. We claim that
  $ Delta_F l<=p F(T_0)+F(U). $
  In the first case of #xr("price-test") the left side is at most $32l-p N<=M$. In the second, $F(U)>=M+k delta slash 2>=32l$. In the third add $p v_0$ to $M$. This proves the claim. It holds under arbitrary positive rescaling and is trivial if $sigma(F)=0$. Since $Delta_F l$ is the cost of the marked crossing, #xr("tensor-dual") proves the modular comparison.
]

#proof(what:[Proof of #xr("liouville")])[
  Take $C=10 B$. By #xr("rate-rules") the tensor $T_0^p$ has rates
  $ (p(s+xi N), p a, p C N). $
  For each fixed $p$ apply #xr("marked-transfer") using #xr("price-aux"). Thus
  $ 32 log w<= p(s+xi N)+32 log w-p v_0+D+16 sqrt(2)p a. $
  Cancel the marked value, divide by $p$ and let $p$ tend to infinity. We obtain $v<=s+3 xi N+16 sqrt(2)a$. All constants entering $C$ were chosen before specifying $T$, its number of legs, its box, its entries or the approximation rates.
]
== A simultaneous bound at finite places <sec-uniform-primes>

#thm([Prime-power Liouville inequality],key:"uniform-primes")[
  With $Phi,cal(L),delta,kappa$ and $C$ as in #xr("liouville"), take $T,N,v$ as there. Let $S$ be any finite set of primes. Suppose that for arbitrarily large positive integers $n$ we have exponents $b_p>=0$ and integral arrays $Y_p$ on the full alphabets of $T^n$ such that
  $ T^n &equiv Y_p mod p^(b_p), quad norm(Y_p)_infinity<=exp(H n), \
    Phi(Y_p)&<=s n quad "whenever" Y_p!=0, \
    norm(T^n)_infinity exp(C N n)&<=product_(p in S) p^(b_p). $
  Then
  $ v-kappa N<=max(s,0). $
  In particular $C$ is independent of $H$ and $S$.
]

#proof[
  Drop the moduli with $b_p=0$, which contribute one to the product. A nonzero integral entry has magnitude at least one. Thus the product condition rules out the empty remaining set. All second logarithms are at most $log(1+n max(0,H))=o(n)$ and all costs at most $n max(s,0)$, including the zero arrays. By #xr("prime-approx") the scalar rates $(max(s,0),0,C N)$ hold. Use #xr("liouville"). If the support is smaller than the given alphabets the same proof works, as #xr("rate-rules") takes subboxes after forming the scalar approximations.
]

The entry bound in this theorem is used after the choice of the precision. For a single scalar one often argues that a congruence of sufficiently large modulus has a unique small lift. Here no modulus is required to dominate the allowed size of the individual lifts.

#cor([Variable sets of places],key:"variable-primes")[
  The set $S$ may vary with $n$. If it has at most $exp(lambda n+o(n))$ elements and $log(1+h(Y_p))<=a n+o(n)$ uniformly in $p$, the same conclusion holds with the additional term
  $ pi lambda+16 sqrt(2)a $
  on the right, for $lambda,a>=0$. Pairwise coprime moduli may replace the prime powers.
]

#proof[
  Use the corresponding two rates in #xr("prime-approx") and $g(I)<=pi$ on the unit disk, then apply #xr("liouville").
]

#cor([A fixed tensor at unbounded precision],key:"unbounded-precision")[
  Suppose $Phi$ is minimal in $K$. Fix a nonzero integral $T$ in the unit disk. Assume that for every $A>0$ the approximation problem of #xr("uniform-primes") with $A$ in place of $C N$ has solutions for arbitrarily large $n$, with one common nonnegative cost rate $s$. We allow $S$ and the bound $H$ to depend on $A$. Then $Phi(T)<=s$. The least possible rate is exactly $Phi(T)$.
]

#proof[
  Fix $N$ and $epsilon>0$. Choose tests by #xr("flat-choice") so that $v=Phi(T)-epsilon$ works throughout the neighborhood. Choose $kappa N<=epsilon$. Now take $A=C N$ for the resulting $C$ and apply #xr("uniform-primes"). This gives $Phi(T)<=s+2epsilon$. Conversely take $Y_p=T^n$ and use a sufficiently large power of a single prime.
]

#ex([Coprime directions])[
  Place a matrix of rank $r>=1$ at two sites of distance one in the disk. Every plane assigns it $log r$, so the empty test list suffices with $v=log r$. Write $N>=1$ for a bound on its logarithmic box size. Fix any loss $epsilon>0$. Once $C$ is taken for $kappa=epsilon slash N$, representatives at the prime powers in #xr("uniform-primes") cannot all have ranks at most $exp(n(log r-2epsilon))$ for arbitrarily large $n$, provided $2epsilon<log r$. Only the product of the prime powers enters the threshold. Replacing the matrix by a shared letter at three noncollinear sites changes the geometric coefficient to half the perimeter.
]

== Comparison with the archive <sec-first-selection>

The construction has now produced the following data together.
+ A closed nonempty family of homogeneous planes. Every member induces a value on all finite lists by grouping and projection, including lists with repeated sites.
+ A member minimal in this family in the pointwise order. This is an order condition on evaluations, without any choice of tensor representatives.
+ For this member the implication of #xr("uniform-primes") for every finite test list, every positive margin and every positive loss.

The third conclusion holds even at a nonminimal member of the family. Minimality is used to pass to a neighborhood on which a _given_ evaluation has a lower bound, as in #xr("unbounded-precision"). Keeping these statements separate is essential when evaluations themselves will depend on a growing parameter.

#source[These are the fields of #raw("P/M82827.w039973") in project 11. Its #raw("w684939") allows varying prime exponents at unbounded powers and uses the entrywise version of the maximum norm condition here. Its support test #raw("w185712") asks for a box, and uses no count of entries outside it. Compare #raw("P/M56687.w103917") for the auxiliary tensor, #raw("P/M59042.w131036") for the uniform estimate and #raw("P/M59042.w303269.w549186") for selection. The implication from the four-cycle obstruction is #raw("P/M19771.w026558.w549186"). Our proof uses the spectral family selected in #xr("flat-choice") and the plane existence input of #xr("sec-plane-existence").]

#problems[
#exercise([Accuracy after a change of scale])[
  Place the legs in a disk of radius $R>0$ centered at $z$. For a homogeneous plane translate by $-z$ and divide positions by $R$. Restate #xr("variable-primes") in the original units. Which of the accuracy and cost parameters change?
]
#exercise([Uniformity on a product])[
  Under the hypotheses of #xr("unbounded-precision"), take a fixed finite list $T_i$ and consider all products $product_i T_i^(m_i)$. Prove that a single test list and margin give the lower bound $Phi(product_i T_i^(m_i))-epsilon sum_i m_i$ on that neighborhood for all multiplicities at once.
]
]
