#import "style.typ": *

= Moving several indices <ch-moving>

#intro[Take a wire and move its ends together along one segment. The value stays zero. Estimating one move at a time can give a strictly positive upper bound. We will prove a convexity theorem which remembers the correlation of the moves. Its algebraic ingredient is the relation between exterior multiplication and contraction.]

== Exterior powers as auxiliary spaces <sec-exterior-move>

Say that $z$ divides $[a,b]$ at $t in [0,1]$ if
$ d(a,z)=t d(a,b), quad d(z,b)=(1-t)d(a,b). $
We have yet to prove existence or uniqueness of such points. Take the indicated points as given. All tensor values in this chapter are spectral values. When several legs share a location, a named leg can still be moved separately.

For $E=QQ^Q$ let $L_i$ denote exterior multiplication by $e_i$, and $D_j$ contraction by $e_j^*$. On $Lambda^k E$ we have
$ D_j L_i + L_i D_j = bold(1)_(i=j) I. $
Indeed applying contraction to $e_i ∧ v$ gives $bold(1)_(i=j) v-e_i ∧ D_j v$. The two summands factor the identity through degrees $k+1$ and $k-1$. Write
$ R=binom(Q,k), quad R_+=binom(Q,k+1), quad R_-=binom(Q,k-1). $

#lem([Tuning the two ratios],key:"move-ratios")[
  Let $q>=2$, $d>0$ and $abs(c)<=d log q$. With $Q=q^n$ there are $1<=k<Q$ such that
  $ frac(d,n) log frac(R_+,R)=c+o(1), quad frac(d,n) log frac(R_-,R)=-c+o(1). $
]

#proof[
  The ratios are $(Q-k) slash (k+1)$ and $k slash (Q-k+1)$. At zero use $floor(Q slash 2)$. For $0<c<=d log q$ use $floor(Q exp(-n c slash d))$. It is at least one, its logarithm differs from $log Q-n c slash d$ by a bounded amount and $k slash Q$ tends to zero. For $c<0$ take the complementary degree for $-c$.
]

#lem([Moving one leg],key:"one-leg")[
  Keep all legs of $T$ fixed except one with $q$ letters. Write $T_x$ for the placement of this leg at $x$. If $z$ divides $[a,b]$ at $t$, then
  $ F(T_z)<=(1-t)F(T_a)+t F(T_b). $
]

#proof[
  Suppose $T!=0$, $d=d(a,b)>0$ and $q>=2$. Other cases follow by transport. In $T_z^n$ the moving leg has $Q=q^n$ letters. Adjoin an auxiliary $R$-letter wire between $a$ and $b$. For each fixed tuple of the unmarked letters write the corresponding vector of $T^n$ as $(v_j)$. The product tensor has entries $v_i bold(1)_(alpha=beta)$, with $alpha$ at $a$, $beta$ at $b$ and $i$ at $z$. It is the sum of the two arrays with entries
  $ sum_j v_j (D_j L_i)_(beta alpha), quad sum_j v_j (L_i D_j)_(beta alpha). $
  The first array is a restriction of $T_b^n$ times an $R$-wire from $a$ to $z$ and an $R_+$-wire from $z$ to $b$. At $z$ use the coefficients of $L_i$, at $b$ those of $D_j$. For the second array start with $T_a^n$, put $D_j$ at $a$ and $L_i$ at $z$, and use wire sizes $R_-,R$ in that order.

  Subtract $d log R$ from the product value and divide by $n$. By #xr("spectral-subset") the value at $z$ is at most $O(1 slash n)$ plus the larger of
  $ F(T_b)+(1-t)frac(d,n)log frac(R_+,R), quad
    F(T_a)+t frac(d,n)log frac(R_-,R). $
  A zero summand may be dropped. Take $c=F(T_a)-F(T_b)$, allowed by #xr("wire-move"). The two expressions converge to the same weighted mean by #xr("move-ratios").
]

== From marginals to couplings <sec-move-couplings>

Let leg $i$ move from $a_i$ to $b_i$ and let $z_i$ divide that interval at $t_i$. If $X_i$ are independent choices of the endpoints with probabilities $1-t_i,t_i$, repeated application of #xr("one-leg") bounds $F(T;z)$ by $bb(E) F(T;X)$. Our aim is to remove independence.

#thm([Coupled choices of endpoints],key:"coupled-move")[
  For every joint distribution $mu$ of the endpoint choices with the indicated marginals we have
  $ F(T;z)<=bb(E)_mu F(T;X). $
  In particular if every $t_i=t$ one can switch all legs simultaneously, giving
  $ F(T;z)<=(1-t)F(T;a)+t F(T;b). $
]

#proof[
  Work on the finite cube of endpoint choices. An affine function of its $r$ binary coordinates has the same mean under all couplings. We reduce to this observation by splitting a tensor into pieces on which the upper bound for its value is nearly affine.

  *The initial table.* Start with the table $f(x)=F(T;x)$ of values at all corners, omitting moves of length zero and singleton legs. Across coordinate $i$ its differences have absolute value at most $d_i log q_i$, by transport. Work on $T^n$. During the splitting we may have adjoined auxiliary wires at fixed endpoints. At any stage a table $h$ means that the value of the current piece at $x$, less the sum of the auxiliary wire values and divided by $n$, is at most $h(x)+o(1)$ for each corner. Initially $h=f$. Drop zero pieces.

  *One split.* Fix a coordinate, write $h_0,h_1$ for the two slices and put $D=h_0-h_1$. Choose $c$ halfway between the smallest and largest entries of $D$. Adjoin the $R$-wire and use the two arrays in #xr("one-leg") for this coordinate, with the ratios tuned to $c$. The marked letter still ranges over $q_i^n$ possibilities. The new upper tables are
  $ (min(h_0,h_1+c),h_1), quad (h_0,min(h_1,h_0-c)), $
  with entrywise minima. To see the unchanged bounds, put both exterior operations at the old endpoint and retain the $R$-wire. To obtain the improved bound in the first table, make its zero slice from the old one slice using the $R_+$-wire. For the improved bound in the second table reverse the move using the $R_-$-wire.

  The new differences in this coordinate are $min(D,c)$ and $max(D,c)$. Thus the range of each has at most half the former width. In every other coordinate, any common two-sided bounds for differences are preserved. Indeed the operations taking minima commute with addition of constants and preserve inequalities. The entries never increase. In particular every further tuning stays in the allowed interval.

  *Iteration.* Given $epsilon>0$, split in each coordinate often enough that every final table has difference range of width at most $epsilon$ in each coordinate. The depth depends on the initial table and $epsilon$, independently of $n$. This also justifies the $o(1)$ convention by induction over a fixed finite tree. At a leaf choose as affine function the value at the zero corner plus its first differences there times the respective coordinates. Telescoping along any path changing each coordinate at most once shows uniform error at most $r epsilon$.

  Apply the independent estimate to each leaf at $z$, keeping all auxiliary legs fixed. Subtract the auxiliary values and divide by $n$ as before. Replacing the independent law by $mu$ costs at most $2r epsilon$ in the mean of the table, by the affine approximation. Its $mu$-mean is at most the $mu$-mean of $f$. Reassemble the splits in reverse. At each node the newly adjoined wire cancels exactly. The cost of taking a sum is at most $g(I)log 2 slash n$ after normalization, where $I$ is the fixed finite set of positions. Let $n$ tend to infinity, then $epsilon$ to zero.
]

#cor([Convexity of distance],key:"spectral-busemann")[
  A division point at a given fraction is unique whenever it exists. Writing it as $[a,b]_t$, one has
  $ d([a,b]_t,[u,v]_t)<=(1-t)d(a,u)+t d(b,v). $
]
#proof[
  Apply simultaneous movement to the two ends of a wire. The case $a=u$, $b=v$ gives uniqueness.
]
== Inserting a point <sec-spectral-insert>

We shall need to introduce new positions with prescribed distances. It is essential that every evaluation on the old positions remain unchanged. We give the argument for both the ordinary and the modular spectrum.

#prop([Extension across an interval],key:"spectral-insert")[
  A spectral space on a finite set can be enlarged to include $[a,b]_t$ for any prescribed $0<=t<=1$. If the space is modular, the enlarged space can be taken modular.
]

#proof[
  The only case to consider is $d(a,b)>0$, $0<t<1$. Divide all values by the original scale so that $F=log phi$. Put $d=d(a,b)$ in this normalization. Then $d<=1$. Seek a spectral point on the enlarged list with a new letter $p$. Prescribe the old evaluations $phi$ on tensors with trivial leg at $p$. On the binary wires $a p$ and $p b$ prescribe $2^(t d)$ and $2^((1-t)d)$. We claim that these prescriptions are consistent. Work in the appropriate compact spectrum, ordinary or modular.

  *Combining tests.* If they fail, there are finitely many nonzero test tensors $U_1,...,U_m$ with prescribed positive numbers $f_i$, including both wires once, and $lambda>1$, such that at every point $psi$ some ratio $psi(U_i) slash f_i$ is at least $lambda$ or at most $1 slash lambda$. This follows by a finite subcover, using open violations with positive margins. We may take the old tensors integral. Extend the prescriptions multiplicatively to formal products of the tests.

  Choose $k$ with $lambda^k>8m$. Put $T=product_i U_i^k$. Make $2m$ variants $V_j$ by replacing one exponent by $0$ or $2k$. Choose positive integers $L,L_j$ such that
  $ frac(1,8m)<frac(L_j f(V_j),L f(T))<frac(1,4m). $
  This is possible by increasing $L$ and rounding. At every $psi$ one variant has $psi(V_j) slash f(V_j)>=lambda^k psi(T) slash f(T)$. Consequently, with
  $ A=L dot T, quad B=⊕_j (L_j dot V_j), $
  one has $psi(A)<psi(B)$. In the modular case #xr("tensor-dual") gives $A ≼_M B$. In the ordinary case it gives restrictions of $A^n$ from $exp(o(n))$ direct copies of $B^n$.

  *Removing the new leg.* Send each formal product with $u$ binary $a p$ wires and $v$ binary $p b$ wires to a product on the old locations by replacing them with
  $ ceil(t u+(1-t)v) $
  binary $a b$ wires. Denote the new tensors by primes, retaining direct sums. On $A$ the two bundles have equal size. Pair them at $p$, summing over the direct summand index. Applied at power $n$ this covector produces exactly $(A')^n$.

  Pull this same covector through the matrix at $p$ on the supply side. In each direct summand word of $B^n$ it is a matrix between the two bundles, of sizes $2^u$ and $2^v$ with $u,v$ now the totals in the word. This matrix can be supplied at $a,b$ from $min(u,v)$ binary wires. When $u<=v$, send the first index to $b$ and put the matrix there. When $u>v$, put it at $a$. The available sum of ceilings is at least $min(u,v)$. Ignore surplus wires by fixing letters. All this can be done separately on each summand, since the block choices are present at the old sites.

  For ordinary comparison this gives the same count of direct copies with primes attached. For modular comparison start with the sign test. Pairing at $p$ adds at most exponentially many terms per output coordinate, so increase the accuracy rate first. Integer corrections stay integral. The pulled-back matrix has integer entries of at most exponential size. Composing it with the remaining local maps still gives that bound since their dimensions are at most exponential. Thus #xr("sign-digits") gives $A' ≼_M B'$.

  In either case the original point satisfies $phi(A')<=phi(B')$. But
  $ phi(A')=L f(T), quad phi(B')<=2 sum_j L_j f(V_j)<L f(T). $
  Here the target has no rounding error and each variant gained at most one binary wire of length at most one. This contradiction proves consistency. Restore the original scale and take the metric quotient.
]

#cor([Geodesic extension],key:"spectral-geodesic")[
  Every finite spectral space embeds with all its values in a complete geodesic spectral space. The extension preserves modularity when it is required.
]

#proof[
  Add midpoints for all pairs from the starting list, then for all pairs in the resulting finite list, and continue. On the union the midpoint operation is continuous by #xr("spectral-busemann"), so extends to the metric completion. Repeated bisection defines an isometric segment, first on dyadic fractions by equality of the total length with the endpoint distance, then everywhere by completeness.

  For each fixed tensor use #xr("wire-move") to extend its values by continuity. To see that the extended values are spectral on a finite list of positive diameter, the scale is the limit of the scales as measured by its shared bit. This limit is positive by the diameter bound. Divide by the scales and exponentiate on nonzero tensors, then use closedness of the spectral conditions. In the modular case the additional inequalities are closed as well.
]

#source[For the coupling argument see OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_], §3, and for insertion in the modular spectrum see #link("https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=14")[_Arithmetic tensor geometry_], §5. The proofs here use the sign test for the modular order. Compare #raw("M19270.v964276") and #raw("M73617.w696864") in project 11 for simultaneous convexity and geodesic extension under the value axioms of the archive.]

#problems[
#exercise([A best coupling])[
  Move the two ends of a $q$-wire on the same segment from $a$ to $b$ with respective fractions $s,t$. Minimize the expected endpoint value over couplings and compare it with the actual value. Interpret the excess for independent moves.
]

#exercise([No loss from extra wires])[
  In #xr("spectral-insert") take $t$ rational. Modify the choice of $k$ so no replacement incurs a rounding error. Check why a direct sum made only at $p$ would have invalidated the argument.
]
]
