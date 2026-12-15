#import "style.typ": *

= Projection with multiplicity <ch-determinant>

#intro[We have constructed a polynomial in many digits. Our points have very special digits, and we have no reason to expect a chosen polynomial to be nonzero on them. We begin to eliminate variables. The essential estimate bounds the degree of an eliminant divided by its multiplicity. Allowing a large multiplicity is what makes the bound uniform in the prime.]

== The projection problem <sec-projection-estimate>

In this chapter $k$ is an infinite field of characteristic $p$. There are $r$ Witt vectors of length $m+1$ and $P=p^m$. Write $S$ for their polynomial ring in the $r(m+1)$ digits. Use $w$ for integer weight, with digit $j$ of each vector having weight $p^j$, and use $|F|_w$ for the largest normalized weight of a monomial of a polynomial $F$. Put $|0|_w=-infinity$.

#defn([The derivative ideals],key:"derivative-ideals")[
  Given $Q in S$ and $c>=0$ put
  $ E_c (Q)=(D_I Q : |I|_w<=c) subset.eq S. $
  We often suppress $Q$. These are increasing ideals. The subscheme defined by $E_c$ consists, on field-valued points, of the locus of contact of order strictly greater than $c$ with $Q=0$ in the coordinates of Witt translation.
]

#lem([Iteration],key:"derivative-iteration")[
  $D_I D_J$ is a $k$-linear combination of $D_K$ with $w(K)=w(I)+w(J)$. In particular
  $ D_J E_c subset.eq E_(c+|J|_w). $
  If a prime ideal $frak(q)$ contains $E_(c+delta)$, then every $R in E_c^rho$ for $rho>=1$ has order strictly greater than $rho delta$ at the generic point of $frak(q)$.
]

#proof[
  In the expansion of $Q(X+_W Y+_W Z)$ first group $Y$ and $Z$. By homogeneity the coefficient of $Y^I Z^J$ can involve only the indicated $D_K$. Grouping the other way gives the composition. Apply the product formula of #xr("witt-contact") to arbitrary polynomial multiples for the ideal statement.

  Every member of $E_c$ has all Taylor coefficients through weight $delta$ in $frak(q)$. Thus over the fraction field of $S slash frak(q)$ its translated polynomial has least weight greater than $delta$. Orders add on products and cannot decrease below the minimum on sums.
]

In each vector retain an initial segment of digits, possibly empty, and denote all retained variables by $x$. Denote the $d$ omitted variables by $y_1,dots,y_d$, with weights $u_1,dots,u_d$. The projection to the retained coordinates is a homomorphism of additive groups. Write $tau$ for translation by independent increments $z_j$ in just the omitted coordinates. It fixes $k[x]$, and
$ tau y_j=z_j+"terms of smaller weight in the increments". $
Indeed the addition formula in a digit is the sum of the digits and a polynomial in lower digits. In this last polynomial every monomial involves a digit of the original vector, since translation of zero gives the increment. In the combined variables $x,y,z$ translation preserves the weight.

#thm([An eliminant of controlled degree per multiplicity],key:"projection-multiplicity")[
  Let $Gamma,delta,b$ be positive integers with
  $ delta<=Gamma, quad Gamma+1<=b delta, quad |Q|_w<=Gamma. $
  If $E_c$ contains a nonzero polynomial in $k[x]$, then for some integer $rho>=1$ there is a nonzero $R in k[x]$ such that
  $ R in E_(c+delta)^rho, quad |R|_w <= Gamma d! b^d rho. $
]

For $d=0$ we can use $Q$ itself. In general the hypothesis says that the locus of high contact does not dominate the retained space. The conclusion makes this failure quantitative after allowing slightly more differentiation. We prove the theorem in three steps.

== Reducing the number of generators <sec-few-generators>

Here is the elementary algebra we use twice. For subspaces of an algebra, products denote spans of products. The zeroth power is the span of one.

#lem([A linear form of normalization],key:"few-generators")[
  Let $L$ be an extension of an infinite field $k$. Let $V$ be a finite-dimensional $k$-subspace of a polynomial algebra in $a$ variables over $L$, and let $pi$ be a $k$-linear map on $V$ of rank at most $a$. There is a subspace $W subset.eq V$ of dimension at most $a$ over $k$ with $pi W=pi V$ and, for some $s>=0$,
  $ V_L^(s+1) subset.eq W_L V_L^s + sum_(j=0)^s V_L^j. $
  Subscripts denote $L$-span. If the generators are homogeneous of degree one for some grading over $L$, the sum of lower powers may be omitted.
]

#proof[
  Suppose $dim_k V>a$ and take a $k$-basis $v_i$. They satisfy a nonzero polynomial relation $F$ over $L$. To see this, compare the number of formal monomials of degree at most $l$ with the dimension of the space of polynomials in $a$ variables of degree at most $l max_i cdeg v_i$. The former grows faster.

  Let $F_e$ be the highest homogeneous piece. Choose a $k$-linear form $lambda$ on $V$ such that $F_e ((lambda(v_i))_i)!=0$ and $lambda$ does not vanish identically on $kerop pi$. Both conditions can be met simultaneously. The excluded sets lie in the zero set of a nonzero polynomial over $L$, and $k$ is infinite.

  Put $V'=kerop lambda$, so $pi V'=pi V$. Write $v_i=v_i'+lambda(v_i)u$ with $v_i' in V'$ and $lambda(u)=1$. Expanding the relation solves for $u^e$ in terms of products of at most $e$ factors from $V'$ and $u$, each with fewer than $e$ copies of $u$. Thus in a product of length $l$ we can reduce the number of copies of $u$ below $e$ without increasing the length.

  Repeat until the remaining subspace $W$ has dimension at most $a$. After all reductions the number of factors outside $W$ is bounded by the sum of the bounds $e-1$ at the individual steps. Take this sum for $s$. Every surviving word of length $s+1$ contains a factor from $W$. In the graded case take the component of degree $s+1$.
]

Apply this lemma with $L=k(x)$, $a=d+1$ and variables $y_1,dots,y_d,t$. Write $U$ for the finite-dimensional $k$-span of the generators $D_I Q$ of $E_c$. By hypothesis
$ (U) L[y]=L[y]. $
Put
$ g=(Gamma+1)P, quad a_j=g slash u_j. $
These are integers since every $u_j$ divides $P$. Take $V$ to be spanned over $k$ by
$ y_1^(a_1),dots,y_d^(a_d), quad t U, $
and project onto the first $d$ coefficients. Row reduction in the resulting $W$, padding by zero if necessary, gives generators of the form
$ y_j^(a_j)+t h_j quad (1<=j<=d), quad t f $
with $h_j,f in U$. It is important here that these choices are over $k$, even though we used the field $L$ to find a relation.

== A monic relation after translation <sec-monic-translate>

Write
$ G_j=z_j^(a_j)+t tau h_j. $
Consider the algebra
$ B=L[y,z,t] slash (G_1,dots,G_d,t tau f). $

#lem([Finiteness],key:"translation-finite")[
  $B$ is finite as a module over $L[y]$. In particular some monic polynomial $M(t) in L[y][t]$ vanishes in $B$.
]

#proof[
  Give $z_j$ cost $u_j$. Also use as generators the finitely many $t tau F$ for a basis $F$ of $U$, each of cost $g$. Coefficients in $L[y]$ have cost zero. These elements do generate the algebra, since translating the unit ideal identity for $U$ and multiplying by $t$ expresses $t$ in the indicated generators. Bound cost on an expression by the maximum of the costs of its words.

  The translate $tau(y_j^(a_j))$ differs from $z_j^(a_j)$ by terms of cost strictly less than $g$. Thus the translates of $V_L$ cost at most $g$, and those of $W_L$ cost strictly less than $g$ in the quotient, by the relations $G_j=0$ and $t tau f=0$. Apply #xr("few-generators"). Every product of $s+1$ translated generators of $V_L$ has an expression of cost strictly below $(s+1)g$. The same holds for products of $s+1$ blocks chosen from
  $ z_j^(a_j), quad t tau F, $
  because the replacements only change terms of smaller cost.

  Any word in our original generators of sufficiently large cost contains $s+1$ such blocks. Indeed the unused powers of the $z_j$ after grouping have total cost less than $d g$. Replacing the blocks strictly decreases cost. Induction leaves only a bounded set of words, proving finiteness. The usual determinant argument for multiplication by $t$ on a finite generating set supplies the monic relation.
]

== The determinant and its small rows <sec-determinant-rows>

We now work over $k[x,y,t]$ before passing to the field $L$. Keep the relations $G_j=0$ and momentarily omit $t tau f=0$. The quotient
$ A=k[x,y,t][z] slash (G_1,dots,G_d) $
is free over $k[x,y,t]$ with basis
$ z^beta, quad 0<=beta_j<a_j, quad A_0:=product_j a_j $
where $A_0$ here denotes the number of basis vectors.

Indeed replace $z_j^(a_j)$ by $-t tau h_j$. The weight in $z$ decreases strictly, since the weights of $h_j$ are at most $Gamma P<g$. Reductions give a unique remainder. For two competing replacements in a monomial, the blocks either agree or can be chosen disjoint. In the latter case replacing both gives a common further reduction. Induction on weight gives independence of choices, extending linearly to polynomials. Each monomial multiple of a relation reduces to zero, proving linear independence in the quotient.

Let $M_f$ be the matrix of multiplication by $t tau f$ on this free module. Put $Delta(t)=det M_f$.

#prop([Three properties of the determinant],key:"determinant-entries")[
  + $Delta$ is nonzero and its leading coefficient in $t$ belongs to $k[x]$.
  + All coefficients of $Delta$ have integer weight at most $Gamma P A_0$ in $x,y$.
  + All coefficients of $Delta$ belong to $E_(c+delta)^rho$, where
    $ rho=card braces(alpha in NN^d: sum_j u_j alpha_j<=delta P). $
]

#proof[
  Over $L[y,t]$ the monic polynomial of #xr("translation-finite") lies in the ideal of $A$ generated by $t tau f$ after localization. Hence its multiplication matrix $M(t) I$ factors through $M_f$. Taking determinants gives $Delta ∣ M(t)^(A_0)$. In particular $Delta!=0$ and its leading coefficient is a unit of $L[y]$. Its membership in $k[x,y]$ then puts it in $k[x]$.

  Write $u dot beta=sum_j u_j beta_j$. Giving $t$ weight zero, reduction never increases combined weight in $x,y,z$. The matrix entry in row $alpha$ and column $beta$ has weight at most
  $ Gamma P+u dot beta-u dot alpha. $
  Summing along any permutation gives the second assertion.

  For $F in U$ every coefficient of $tau F$ of $z$-weight at most $delta P$ lies in $E_(c+delta)$ by #xr("derivative-iteration"). Reduce the coefficient ring modulo that ideal, and also set to zero all $z$-monomials of weight greater than $delta P$. Each $G_j$ vanishes there, since $g>delta P$. So does every $z^beta t tau f$. The same is consequently true of its remainder. In the rows with $u dot alpha<=delta P$, every entry lies in $E_(c+delta)[t]$. All these rows belong to the basis box because $delta P<g$. Each determinant term takes one entry from each of these $rho$ rows.
]

#proof(what:[Conclusion of the proof of #xr("projection-multiplicity")])[
  Take $R$ to be the leading coefficient of $Delta$. It remains to compare the cardinality of the box with that of the small rows. The nonnegative real simplex $u dot z<=delta P$ is covered by the unit cubes whose lower corners are the counted lattice points, by rounding down. Hence
  $ rho >= frac((delta P)^d,d! product_j u_j), quad
    frac(A_0,rho)<=d! (frac(Gamma+1,delta))^d<=d! b^d. $
  The three determinant properties give all the claims.
]

#source[In project 11, #raw("M90124.w068381") is the reduction of the number of generators, #raw("w223609") is the monic relation and #raw("v253241") is the determinant estimate. The estimate with a derivative ideal and a factorial is #raw("M00775.w342158"). The proof above uses the same box and the same count of small rows.]

#problems[
#exercise([A test in one variable])[
  Compute the determinant for one omitted variable with $a_1=2$, $tau h_1$ constant in $z$ and $tau f=b_0+b_1 z$. Which coefficients are forced into the first and second powers of $(b_0,b_1)$?
]

#exercise([Why the projection is needed])[
  In the proof of finiteness find the step that would fail if the polynomials of $U$ had a common zero over an algebraic closure of $L$. Give an example in which the image of the contact locus is dense and no eliminant exists.
]

#exercise([Anisotropic precision])[
  Replace the small rows by those of integer weight at most $a$ with $0<a<g$. Obtain the bound using $d!(g slash a)^d$, and identify the hypothesis needed on low Taylor coefficients.
]
]
