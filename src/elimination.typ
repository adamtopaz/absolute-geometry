#import "style.typ": *

= Elimination in the Witt group <ch-elimination>

#intro[An irreducible polynomial in one variable is coprime to its derivative if that derivative is nonzero. In positive characteristic the second qualification matters. In Witt coordinates the invariant derivative in the first digit generates, by taking $p$th powers, the invariant derivatives in all the higher digits. This observation lets us remove a digit at a time.]

== First derivatives and Frobenius <sec-vectors-Witt>

Continue with the notation of #xr("ch-determinant"), taking $k$ algebraically closed for now. Write $partial_(i,j)^W$ for the operator $D_I$ for the multi-index with one unit in digit $j$ of vector $i$. The product formula makes it a derivation.

#prop([Invariant vector fields],key:"witt-vector-fields")[
  These derivations form a basis over $S$ of the $k$-derivations of $S$, and
  $ (partial_(i,j)^W)^p = partial_(i,j+1)^W, $
  interpreting the right side as zero in the last digit. Every irreducible polynomial $F in S$ has $partial_(i,0)^W F!=0$ for some $i$.
]

#proof[
  Translation by $V^j [T]$ changes no digit below $j$, and adds $T$ to digit $j$. Hence the matrix in the ordinary coordinate derivatives is triangular with diagonal one.

  Translate vector $i$ by the sum of $p$ independent increments $V^j [T_l]$. The coefficient of $T_1 dots T_p$ is the $p$-fold iterate of the derivation. It is also the coefficient of $T^p$ after all the $T_l$ have been set equal to $T$. Indeed, in total degree $p$ every other exponent vector has a free orbit under cyclic permutation, with all coefficients on that orbit equal. In characteristic $p$ its contribution vanishes. The equal-increment translation is by
  $ p V^j [T]=V^(j+1)[T^p] $
  by #xr("witt-v"), which gives the identity.

  If all the first-digit derivations killed $F$, the power identity and the triangular matrix would imply that every ordinary derivative killed $F$. All monomial exponents would be divisible by $p$. Perfection of $k$ would make $F$ a $p$th power.
]

#ex([The first carry again])[
  At length two write $X=X_0$ and $Y=X_1$. Then
  $ partial_0^W=partial_X-X^(p-1) partial_Y, quad partial_1^W=partial_Y. $
  In particular $(partial_0^W)^p Y=-(p-1)! =1$ in $k$. Changing the additive group to the coordinatewise additive group would lose this property. The first carry supplies the term that makes the derivative act on the next digit.
]

== Forgetting one more digit <sec-one-more-digit>

Keep the integers $Gamma,delta,b$ of #xr("projection-multiplicity"). Suppose $d$ digits have already been omitted. Call a retained digit terminal if there is no later retained digit in its vector. Let $Y$ be a terminal digit of positive index and write $x'$ for all the other retained variables.

#prop([One step of elimination],key:"eliminate-step")[
  Suppose $p>=d! b^(d+1)$ and $E_c$ contains a nonzero polynomial in $k[x',Y]$. Then $E_(c+2delta)$ contains a nonzero polynomial in $k[x']$.
]

#proof[
  Suppose the conclusion fails. Localizing at the nonzero elements of $k[x']$ leaves a proper ideal. Thus there is a prime $frak(q)$ containing $E_(c+2delta)$ and meeting $k[x']$ only in zero.

  By #xr("projection-multiplicity") there are $rho>=1$ and a nonzero polynomial $R in k[x',Y]$ with
  $ R in E_(c+delta)^rho, quad |R|_w<=Gamma d! b^d rho. $
  By #xr("derivative-iteration") its order at the generic point of $frak(q)$ exceeds $rho delta$.

  Factor $R$ over $k[x',Y]$. The factors are also irreducible in $S$. Every factor $F$ in $frak(q)$ depends on $Y$, so it has integer weight at least $p$. Since highest weights add, the number of such factors, counted with multiplicity, is at most
  $ frac(P Gamma d! b^d rho,p) <= P rho delta. $
  Factors outside $frak(q)$ have order zero. If each factor in $frak(q)$ had some first-digit derivative outside it, every such factor would have order $1 slash P$. By additivity the order of $R$ would then be at most $rho delta$, a contradiction.

  For some factor $F in frak(q)$ all its first-digit derivatives therefore lie in $frak(q)$. By #xr("witt-vector-fields") at least one of them, say $G$, is nonzero. It still lies in $k[x',Y]$ because the retained digits are initial segments. Its weight is strictly smaller than that of $F$, so $F$ does not divide $G$. The two are coprime in $k(x')[Y]$ by Gauss's lemma. A Bézout identity with denominators cleared produces a nonzero member of $frak(q) sect k[x']$, the required contradiction.
]

#cor([Reaching the first digits],key:"eliminate-iterate")[
  Write $l=r m$ and $x_0=(X_(i,0))_(i=1)^r$. If $Q!=0$ and $p>=l! b^l$, then there exist $rho>=1$ and $0!=R in k[x_0]$ with
  $ R in E_((2l+1)delta)^rho, quad |R|_w<=Gamma l! b^l rho. $
]

#proof[
  Begin with $Q in E_0$. Apply #xr("eliminate-step") successively to the $l$ positive-index digits, omitting the highest remaining index in a vector each time. For $0<=d<l$ the required inequality follows from $d! b^(d+1)<=l! b^l$. Apply #xr("projection-multiplicity") one last time with $d=l$.
]

This already suffices for a zero estimate with multiplicities. For a polynomial identity used in the abc argument we will need a member of the ideal itself.

== Removing an ideal power <sec-remove-power>

#lem([Frobenius extraction],key:"remove-power")[
  Let $J$ be an ideal in a polynomial ring $S$ in $s$ variables over a perfect infinite field of characteristic $p$. Give the variables arbitrary positive weights. Let $x$ be a subset of the variables and suppose
  $ 0!=R in J^rho sect k[x], quad |R|_w<=rho B $
  with $rho>=1$ and $B>=0$. Then $J sect k[x]$ contains a nonzero polynomial of weight at most $(s+2)B$.
]

#proof[
  Choose a finite-dimensional span $U$ of generators of $J$. Apply #xr("few-generators") to $t U$ in the polynomial ring with one extra variable $t$, projecting to zero. Using the grading by $t$-degree, we obtain an ideal $I subset.eq J$ generated by at most $s+1$ elements and an integer $a$ with
  $ J^(a+1)=I J^a, quad J^(a+b) subset.eq I^b quad (b>=0). $
  Indeed after the homogeneous reduction one cancels $t^(a+1)$ and takes ideal spans. The second inclusion follows by induction.

  Let $l=p^v$ be large, and let $J^([l])$ denote the ideal generated by the $l$th powers of elements of $J$. Any product of $(s+1)(l-1)+1$ generators of $I$ repeats some generator at least $l$ times. Thus for
  $ b=ceil(frac(a+(s+1)(l-1)+1,rho)) $
  we have $R^b in J^([l])$. Write uniquely
  $ R^b=sum_(0<=alpha_j<l) X^alpha G_alpha^l, $
  using the full set of variables $X$. This is the free basis decomposition over the subring of $l$th powers. Since $R^b$ belongs to $J^([l])$, all the $G_alpha$ belong to $J$. To check this directly, expand the polynomial multipliers in any expression as a sum of multiples of $l$th powers from $J$ in the same basis.

  Disjointness of the exponent classes implies every nonzero $G_alpha$ uses only $x$ and has weight at most $b rho B slash l$. Since $b rho slash l$ tends to $s+1$, this is at most $(s+2)B$ for large $v$. At least one coefficient is nonzero.
]

#rem([The size of the bound])[
  With integral weights the same argument gives $(s+1)B$ by discreteness, and likewise after any fixed rescaling of integral weights. We retain the slightly larger constant to simplify comparison with the arithmetic source.
]

== Returning to ordinary homogeneous polynomials <sec-ordinary-elimination>

For a polynomial $H$ over $k$ in $r$ ordinary variables set
$ H^sharp=H(X_(1,0)^P,dots,X_(r,0)^P). $
This extends the notation of #xr("sec-jets-weight") to coefficients in $k$. It leaves the coefficients unchanged.

#thm([Elimination with bounded differentiation],key:"elimination")[
  Set
  $ kappa(r,m,N)=(r(m+1)+2)N (r m)! (N+1)^(r m). $
  Let $N>=1$ be an integer and $p>kappa(r,m,N)$. For every nonzero weighted homogeneous $Q in S$ of normalized weight at most $N$ there is a nonzero ordinary homogeneous polynomial $H$ with
  $ cdeg H<=kappa(r,m,N), quad
    H^sharp in E_(2r m+1+r) (Q). $
  This assertion holds over every field $k$ of characteristic $p$.
]

#proof[
  Work first over an algebraic closure. Take $Gamma=N$, $delta=1$, $b=N+1$ in #xr("eliminate-iterate"). Apply #xr("remove-power") with $s=r(m+1)$ and $B=N(r m)!(N+1)^(r m)$. The result is a nonzero polynomial $G$ in the first digits, in $E_(2r m+1)$ and with normalized weight at most $kappa(r,m,N)$. The ideal is homogeneous, since its indicated generators are. Take a nonzero homogeneous part of $G$.

  For each monomial of this part, reduce the exponents componentwise modulo $P$ to the interval $[0,P-1]$. Choose a maximal vector $alpha$ among the resulting vectors for the componentwise order. Take the Hasse derivative $D_alpha$ in the first digits alone. On the polynomial in these digits it is the ordinary Hasse derivative, because the first digit adds ordinarily. The identity
  $ (1+T)^(P q+a)=(1+T^P)^q (1+T)^a quad (0<=a<P) $
  shows that only the terms with exactly the chosen remainder vector survive. Their remaining exponents are multiples of $P$ and their coefficients are unchanged. The result is a nonzero $H^sharp$ of the claimed degree. Since $|alpha|_w<=r$, #xr("derivative-iteration") gives the asserted ideal membership.

  Finally, for a fixed homogeneous degree the intersection of the subspace of sharp polynomials with the indicated ideal is obtained by linear algebra over the original field. In computing the degree piece of the ideal one uses homogeneous multipliers of the complementary weights. All spaces are finite-dimensional and field extension preserves kernels and images. A nonzero intersection over the closure therefore descends.
]

#cor([Bounds on the multipliers],key:"homogeneous-multipliers")[
  With $h=cdeg H$, write
  $ H^sharp=sum_(|I|_w<=2r m+1+r) L_I D_I Q. $
  We can choose $L_I$ of normalized weight at most $h$. More precisely each nonzero product may be taken homogeneous of normalized weight $h$.
]

#proof[
  Keep only the part of the expression of weight $h$. Each nonzero $D_I Q$ has nonnegative weight.
]

The differentiation allowance for two Witt vectors is $4m+3$. This is precisely the bound used in #xr("sec-differentiate-section"). It grows linearly with the depth. The potentially very large bound on $cdeg H$ has a different role. It will enter a second set of equations, after the estimate on contact has already been used.

#source[In project 11, #raw("M00775.w263877") is the assertion about first derivatives and #raw("w491570") is elimination of one digit. The Frobenius extraction is #raw("M90124.w805746"). The final statement with this value of $kappa$ is #raw("M18430.w142816"), universally quantified in #raw("w711835") and proved in #raw("M85002.elim").]

#problems[
#exercise([An inseparable equation])[
  At length two compute $E_c$ for $Q=X_1^p$ for $c<1$ and for $c=1$. Compare with $X_1$. Explain why the proof of #xr("eliminate-step") factors the eliminant before taking first derivatives.
]

#exercise([The last Hasse derivative])[
  Find a homogeneous $G$ in two first digits for which two maximal remainder vectors are incomparable. Carry out both extractions in #xr("elimination").
]

#exercise([An arbitrary field])[
  Write the descent in the proof of #xr("elimination") as a rank comparison of two explicit finite matrices. Show that the degree $h$ can be preserved.
]
]
