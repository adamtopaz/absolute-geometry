#import "style.typ": *

= Comparison modulo the integers <ch-modular>

#intro[Suppose two arrays are congruent modulo a large integer. Multiplying by a suitable fraction can make their difference invisible in $RR slash ZZ$. We would like to test many such congruences with one notion of size. The coefficient of the array we test must be free to vary. This seemingly minor freedom is what allows us to substitute one approximation into another.]

== A test with bounded matrices <sec-sign-test>

Throughout this chapter the set $I$ of locations is fixed and has at least two elements. Use $norm(T)_infinity$ for the largest absolute entry and $norm(T)_1$ for the sum of the absolute entries. All estimates for errors are entrywise unless otherwise specified. Write
$ X approx_delta Y quad "if" quad norm(X-Y-Z)_infinity<=delta $
for some integral array $Z$. Thus the correction may be different at each entry.

#defn([Modular comparison],key:"mod-test")[
  For integral arrays $S,T$ write $S ≼_M T$ if for every $eta>0$ and every $C>=1$, at every sufficiently large $n$ and for every real $theta$, there is a representation
  $ theta S^n approx_(exp(-C n)) sum_(j=1)^J 2^(-h_j) L_j (T^n), quad J<=exp(eta n). $
  Each $L_j$ is a product of local matrices with entries in $\{-1,0,1\}$, called a sign restriction. The $h_j$ are nonnegative integers. The threshold for $n$ may depend arbitrarily on $C$ and $eta$ but is uniform in $theta$.
]

Here $n$ measures repetitions. For instance if $S$ has $q$ letters at a location, $S^n$ has $q^n$ there. A sign restriction can sum exponentially many terms. It sends integers to integers, and increases the supremum norm by at most the number of input entries.

#lem([Binary digits],key:"sign-digits")[
  In proving #xr("mod-test") one may use arbitrary real coefficients outside integer local matrices of magnitude $exp(O(n))$. The constant in this bound may depend on the accuracy and copy rates. It suffices to obtain this version for every pair of rates.
]

#proof[
  Use rates $eta slash 2$ and $2C$. Each local matrix is a linear combination of $O(n+1)$ sign matrices by binary expansion with the sign of each entry retained. The number of locations is fixed. Expansion thus multiplies the number of terms by only a polynomial in $n$. After moving powers of two outside, every array being multiplied by a scalar is integral of norm at most $norm(T)_1^n$. Reduce the scalar modulo one. Truncate its binary expansion to $b n$ places, with $b$ an integer satisfying
  $ b log 2 > 2C + eta + log max(1,norm(T)_1). $
  Even after summation the extra error is at most $exp(-2C n)$ for large $n$. Each retained digit gives one term. The total count is eventually at most $exp(eta n)$.
]

#prop([Two precision conventions],key:"two-precision")[
  On integral arrays #xr("mod-test") is equivalent to the following condition. For every $epsilon>0$ and integer $c>=1$ at all large $n$ one can write
  $ S^n=P_n+G_n+E_n, quad G_n in 2^(c n) ZZ^"entries", quad norm(E_n)_infinity<=2^(-c n). $
  The tensor $P_n$ is a restriction of at most $2^(epsilon n)$ direct copies of $T^n$. Its local matrices are dyadic, with absolute values and reduced denominators bounded by $2^(O(n))$.
]

#proof[
  First test with $theta=2^(-c n)$, $eta=epsilon log 2$ and $C>(2c+1)log 2$. Discard terms with $h_j>b n$ for a sufficiently large fixed $b$. Their total norm is at most $exp(eta n) 2^(-b n) norm(T)_1^n$. After multiplication by $2^(c n)$ the two errors together are at most $2^(-c n)$ for large $n$. The integer correction has become divisible by $2^(c n)$. Absorb each remaining coefficient into one matrix on its own direct summand. The bounds on $h_j$ give the two required height bounds.

  Conversely, given $eta,C$, choose $epsilon log 2<eta slash 2$ and a positive integer $b$ such that $b log 2>2C+log max(1,norm(S)_infinity)$. Reduce $theta$ modulo one and round down to $theta'$ with denominator $2^(b n)$. Use the asserted decomposition with $c>b$. Then $theta' G_n$ is integral and the sum of the rounding and small errors is at most $2 exp(-2C n)$. Separate the direct summands of $P_n$. Clear all dyadic denominators on each local matrix by one power of two of size $2^(O(n))$ and incorporate the reciprocal into the scalar outside. The proof of #xr("sign-digits") absorbs these factors, the fixed factor two in the error, and the polynomial increase in the count.
]

The two definitions make different operations transparent. The first passes easily through integer matrices. The second allows us to work at a prescribed scale of divisibility. In each direction the proof changes the required rate before choosing $n$.

== The order laws <sec-order-laws>

#prop([Substitution],key:"mod-trans")[
  Modular comparison is transitive, contains rational restriction and is unchanged by rescaling either tensor by a nonzero rational number whenever both resulting arrays are integral. It therefore extends to rational tensors by clearing denominators.
]

#proof[
  A rational restriction, raised to power $n$, has local matrices whose denominators can be cleared using powers of fixed integers. The resulting integer entries have size at most exponential in $n$. Use #xr("sign-digits") including the multiplier $theta$ in the scalar. This includes reflexivity.

  Suppose $S ≼_M T ≼_M U$. To approximate $theta S^n$ use the first comparison with rates $eta slash 4$ and $2C$. For each of its summands approximate $2^(-h_j) T^n$ by the second comparison with copy rate $eta slash 4$. If $T$ has $D$ entries, a sign restriction increases the inner error by at most $D^n$. Take inner accuracy rate $2C+eta+log max(1,D)$. Integer corrections pass through the outer sign restrictions. The composed matrices have integral entries of at most exponential size. Apply the digit argument to the resulting sums, whose error is at most $2 exp(-2C n)$. The inner threshold works simultaneously for all the outer multipliers. Finally scalar rescalings in either direction are rational restrictions.
]

#lem([Packing row sums],key:"packing-rank")[
  Let $A$ be a real $m times m$ matrix of rank $r$, with $norm(A)_infinity<=R$ and $A approx_(1 slash (16 m)) I_m slash 2$. Then
  $ m log 2 <= r log (1+8m R). $
]

#proof[
  The $2^m$ subset sums of rows lie in a ball of radius $m R$ in the row space with its induced supremum norm. Two different sums differ in some coordinate by a quantity within $1 slash 16$ of a number in $ZZ+1 slash 2$. They have distance at least $7 slash 16$. Balls of radius $1 slash 8$ about them are disjoint. Comparing their volumes in the row space with that of the ball of radius $m R+1 slash 8$ gives the assertion.
]

#cor([The cut tests survive],key:"mod-cut")[
  If $S ≼_M T$, the rank of every flattening of $S$ is at most that of the corresponding flattening of $T$.
]

#proof[
  Group locations on each side of a cut. A tensor product of sign matrices is a sign matrix. By rational row and column operations the resulting comparison is $I_r ≼_M I_s$ for the two ranks. If $r>s$, choose $eta>0$ with $exp(eta)s<r$. Use $theta=1 slash 2$ and $C>1+log r$ with $C>=1$. The approximating matrix $A$ has rank at most $exp(eta n)s^n$ and entries at most $exp(eta n)max(1,s)^n$ in absolute value. For $m=r^n$ the right side of #xr("packing-rank") is $O(n exp(eta n)s^n)$, a contradiction.
]
#prop([Semiring laws],key:"mod-semiring")[
  The relation $≼_M$ is preserved by products, direct sums, grouping locations and adjoining singleton legs.
]

#proof[
  Take integral representatives. Tensoring the comparison with $U^n$ preserves integer corrections and amplifies the error by at most $max(1,norm(U)_infinity)^n$. Increase the accuracy rate first. Grouping uses tensor products of local matrices, and a singleton leg uses the identity. If only one location remains, use the trivial order in which all nonzero vectors are equivalent. The case of zero supply follows from #xr("mod-cut").

  For the direct sum suppose $S ≼_M T$ and $T != 0$. We can make $T$ primitive integral by #xr("mod-trans"). A fixed finite sum of sign restrictions of $T$ equals $S$. Indeed Bézout gives one from its entries, with repetition and changes of sign, and we can place these entries separately at the desired output coordinates. Let $R>=1$ bound the number of summands.

  At power $n$, both $S ⊕ U$ and $T ⊕ U$ give a block for each word in two letters. For words using the first letter $j$ times the required operation is a comparison of $S^j$ with $T^j$, tensored with $U^(n-j)$. If $j>=alpha n$, use rate $eta slash 4$ and accuracy rate
  $ frac(2C+log max(1,norm(U)_infinity),alpha) . $
  This works for all such $j$ once $n$ is large. For smaller $j$, use the exact sum of at most $R^j$ restrictions with the multiplier outside, having fixed $0<alpha<1$ so that $alpha log R<eta slash 4$. Each word has a separate local block at every location. For each fixed $j$, put the maps for all its words on those blocks simultaneously, permuting factors into the indicated order. The scalars are the same for all these words. The other blocks are zero. We have at most $(n+1)exp(eta n slash 4)$ terms in total and maximum error at most $exp(-2C n)$. Use #xr("sign-digits").
]

== Recovering the order from numbers <sec-mod-dual>

Call a spectral point *modular* if it is monotone also for $≼_M$. This is a closed condition. The modular spectrum contains the flattening ranks. A modular spectral space requires this condition on each finite subset. It can equivalently be tested on all placed comparisons by #xr("mod-semiring").

#ext([Strassen duality],key:"strassen-dual")[
  Use a commutative semiring of nonzero elements with a preorder compatible with addition and multiplication. Suppose $x<=x+y$, the sums of units have their usual order, and every element lies between the unit and a finite sum of units. For any $X,Y$, the inequalities $phi(X)<=phi(Y)$ for all monotone homomorphisms to the positive reals preserving one are equivalent to the existence of integers $k_n>=1$ with
  $ log k_n=o(n), quad X^n<=k_n dot Y^n. $
]

See A. Wigderson and J. Zuiddam, #link("https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=39")[_Asymptotic spectra_], Theorem 3.22 and the definitions of the Strassen and asymptotic preorders. In our applications $x<=x+y$ is projection. The bounds by sums of units were proved in #xr("sec-spectral-points"). The order on the integers follows from #xr("mod-cut") even for modular comparison. A homomorphism extends by assigning zero to the zero tensor.

#thm([Two dualities],key:"tensor-dual")[
  For nonzero rational tensors $S,T$ the following tests are exact.
  + If $phi(S)<=phi(T)$ at all spectral points then $S^n prec.eq k_n dot T^n$ for $log k_n=o(n)$, and conversely.
  + $S ≼_M T$ if and only if $phi(S)<=phi(T)$ at all modular spectral points.
]

#proof[
  The first is #xr("strassen-dual") for rational restriction. For the second, only sufficiency needs proof. Apply the same theorem using #xr("mod-semiring") to get
  $ S^j ≼_M k_j dot T^j, quad log k_j=o(j). $
  Fix $eta,C$ and integral representatives with primitive $T$. Fix a block size $j$ with $log k_j<=eta j slash 4$. Write $n=j t+r$ with $0<=r<j$. Use the comparison at power $t$, multiplier $theta$, copy rate $eta j slash 4$ and accuracy rate $3C j$. Split its direct copies, costing a factor $k_j^t$. The remaining $S^r$ is a sum of boundedly many sign restrictions of $T^r$ as in #xr("mod-semiring"). Multiply by this exact sum. Integer corrections stay integral and the amplification is bounded independently of $n$. The error is eventually at most $exp(-C n)$ and the count at most $exp(eta n)$. This proves the defining test at every large power.
]

The first duality will be used for exact manipulations inside a comparison. One additional point matters. A sequence of rational restriction matrices of unknown height cannot simply be inserted in an error estimate. We shall fix the matrices once on blocks of bounded size.

#lem([A finite list of products],key:"block-restrict")[
  Let $R,S$ be nonzero integral tensors. For a fixed finite list $U_i$ of rational tensors suppose that at every spectral point, with $F=log phi$, one has
  $ F(U_i)<=a_i F(R)+b_i F(S), quad a_i,b_i>=0. $
  For every $epsilon>0$, for all sufficiently long words $i_1,...,i_l$, take integers $A>=sum_j a_(i_j)+epsilon l$ and $B>=sum_j b_(i_j)+epsilon l$. The product of the $U_(i_j)$ is a sum of at most $exp(epsilon l)$ scalar multiples of integer restrictions of $R^A S^B$. Matrix entries have size $exp(O(l+A+B))$ uniformly in the word.
]

#proof[
  A zero factor is immediate. Choose $d$ with $1 slash d<epsilon slash 2$. Apply the first duality to $U_i^d$ and $R^ceil(d a_i) S^ceil(d b_i)$. For each $i$ fix one sufficiently large power $t_i$ so the copy count is at most $exp(epsilon d t_i slash 2)$. Each direct copy gives one product of rational local maps. Clear denominators, leaving an external scalar.

  Group equal letters. Use blocks of length $d t_i$, and expand the bounded remainder of each type into pure tensors. The total cost of rounding the exponents is at most $l slash d$ per resource. Extra factors of $R,S$ supply units by selecting nonzero entries and dividing the result by a scalar. The finitely many remainders cost a fixed factor in the number of terms, absorbed for large $l$. Every matrix used is a tensor product of fixed integer matrices up to permutations, giving the height bound.
]

#source[The test is #raw("w451035") with #raw("v233276") in project 11, #raw("M64375.lean"). Compare Definition 5.1 and Lemmas 5.2–5.3 of #link("https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf")[_Arithmetic tensor geometry_]. The row packing argument and the fixed block device can also be found in J. Rodgers, #link("https://doi.org/10.5281/zenodo.25220760")[_An arithmetic system of measured subspaces_], Lemmas 3.57 and 4.5. The latter reconstructs the arithmetic archive. Here the cut test is reduced to packing by passing to the identity matrix, and both dualities use the same semiring theorem.]

#problems[
#exercise([The coefficient matters])[
  Explain why the test with $theta=1$ alone is vacuous. Show that it suffices to have the test for $theta=2^(-c n)$ with error $2^(-2c n)$ for every positive integer $c$, using the same subexponential count requirement. Allow $c$ to increase before applying #xr("two-precision").
]

#exercise([Testing a line])[
  Prove that for two locations the three conditions of exact restriction, modular comparison and inequality of matrix ranks are equivalent. What does this imply for comparisons of two products of wires along a common path after grouping the locations on the two sides of any edge?
]
]
