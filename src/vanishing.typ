#import "style.typ": *

= A global vanishing principle <ch-vanishing>

#intro[A small integer divisible by a larger positive integer must be zero. We first turn this observation into a linear construction with ordinary polynomials. Its extension to Witt jets is a substantial arithmetic theorem in the source. We state that input explicitly, including the order of its quantifiers. It is the global step in our deduction of abc.]

== The ordinary argument <sec-integer-zero>

Let
$ h(x)=log max(1,abs(x)) quad (x in ZZ), $
and write $h(F)$ for the maximum of the coefficient heights of an integral polynomial, with $h(0)=0$. Work with integer coordinates $z_l$ indexed by a finite set $I$. Let $J>0$ measure their scale. Choose $tau_l>=0$ with $h(z_l)<=J tau_l$. Give the variable $X_l$ weight $tau_l$. Denote by $P_(tau,<=gamma)$ the span of the monomials of weight at most $gamma$.

Let $rho_i$ be integral polynomial equations satisfied at $z$. Suppose $u_f$ are integral polynomials such that $u_f (z)$ are positive and pairwise coprime. Fix nonnegative integers $g_f$. Think of $u_f^(g_f)$ as the equations of divisors with prescribed multiplicities.

#prop([The integer comparison],key:"integer-comparison")[
  Suppose an integral $F in P_(tau,<=gamma)$ has at most $L$ terms, $L>=1$. Assume that for each $f$ it is an integral polynomial combination of $u_f^(g_f)$, the $rho_i$, and polynomials already known to vanish at $z$. Then
  $ gamma J+h(F)+log L < sum_f g_f log u_f (z)
    quad ==> quad F(z)=0. $
]

#proof[
  Evaluation bounds the absolute value by $L exp(h(F)+gamma J)$. Each $u_f (z)^(g_f)$ divides the value, so their product divides it. The inequality puts the upper bound below this product.
]

Several features of the argument will persist. The divisibility is required separately for each $f$. The exponent on the right is a sum, using coprimality at the point. The left side uses an upper bound on the growth of *each* monomial. Finally a polynomial proved to vanish in one step can serve as an equation at the next.

== Linear systems on a jet space <sec-null>

Let $n,k>=1$ be integers. At a prime $p$ take $K=Fbar _p$. Let $P$ now denote the $K$-algebra of polynomials in $I$ vectors of length $n$. Use the weights of #xr("sec-jets-weight"), so that digit $a$ of vector $l$ has weight $tau_l p^(a+1-n)$. Write
$ L_k=P_(1,<=k). $
For each $i$, let $r_i$ be the Witt vector obtained by evaluating $rho_i$ on the universal vectors. Write $cal(R)_k$ for the image of the span of the monomials of ordinary jet weight in $[1,k]$ in independent vectors $R_i$ of length $n$, by substituting $R_i=r_i$. Every element of $cal(R)_k$ vanishes at $j_n (z)$. The lower cutoff is one. At length $n>1$ this excludes some nonconstant monomials.

Use $s$ successive rounds, numbered from zero. In round $j$ take polynomials $u_(j f)$ indexed by a finite set $Phi$, exponents $g_(j f)>=0$ and a real number $gamma_j>=0$. Use the same index set throughout by padding with $u=1$, $g=0$ if necessary. Recall the polynomial $u^sharp$ from #xr("sec-jets-weight"). In products of linear subspaces take the linear span of all products, and write $⟨ v ⟩$ for the span of one vector.

#defn([Successive spaces of equations],key:"null-spaces")[
  Set $cal(N)_0=0$. Given $cal(N)_j$, define
  $ M_(j f)=
     (⟨ (u_(j f)^sharp)^(g_(j f)) ⟩+cal(R)_k+cal(N)_j) L_k, $
  $ cal(N)_(j+1)=cal(N)_j+
     (L_k sect P_(tau,<=gamma_j) sect ⋂_(f in Phi) M_(j f)). $
]

All the spaces in this definition concern one prime, even though the data defining them are independent of the prime. The intersection imposes all divisibilities at once. The addition of $cal(N)_j$ outside the intersection keeps earlier equations even if the next weight cutoff is smaller. The multiplier bound in $M_(j f)$ is part of the definition. In particular, unrestricted ideal membership would be insufficient here.

#ex([An equation error])[
  Take $rho=X-Y^e Z$. A polynomial evaluated at $X$ is the sum of its Taylor coefficients at $Y^e Z$ multiplied by monomials in the digits of $r=X-Y^e Z$. A monomial in the error of weight in $[1,k]$ already belongs to $cal(R)_k$. For weights below one, one needs divisibility of the coefficients by the marked factor. This is the reason for retaining a margin for differentiation in #xr("loss-contact").
]

== The arithmetic input <sec-global-input>

We fix the following size conditions. The numbers of coordinates, equations and divisors per round are all at most $a$. Assume
$ 1<=a<=k, quad 1<=n<=k, quad 0<=s<=k. $
Given a threshold $B>=1$, require the following inequalities.
+ $J>=B$, $h(z_l)<=J tau_l$ and $0<=tau_l<=1 slash 4$.
+ All $rho_i$ and $u_(j f)$ have degree at most $k$ and coefficient height at most $J slash B$. Each $rho_i (z)=0$.
+ In each round, $0<=g_(j f)<=k$. The integers $u_(j f) (z)$ are positive and pairwise coprime within the round, with logarithms at most $J slash 4$.
+ The height margin in each round is
  $ 0<=gamma_j, quad
    gamma_j+frac(1,k)<=sum_f g_(j f) frac(log u_(j f) (z),J). $

#imp([Global vanishing on Witt jets],key:"global-vanishing")[
  There is a positive integer $cal(B)(a,s,n,k)$ for which the preceding conditions with $B=cal(B)(a,s,n,k)$ have the following consequence. For any nonzero integer $M$ with $h(M)<=k J$, one can find a prime $p>k$ with $p ∤ M$ such that
  $ F(j_n (z))=0 quad "for every" F in cal(N)_s. $
  One choice of $cal(B)$ is given in #xr("sec-explicit-scale").
]

The assertion concerns a *single* prime simultaneously for all the equations of the last space. The data $z,rho,u,g,tau,gamma,M$ are chosen first. Once this prime is known, a section constructed by linear algebra over its algebraic closure may be used. There is no requirement to lift that section to a polynomial of small height over the integers.

#source[This is the assertion #raw("M56484.v285448") of project 11, lines 87–102, with the uniform quantifiers #raw("M09223.w877623"). The theorem supplying it is #raw("M51623.w873140.w794403"). It applies #raw("M95433.w586686") to two further results. The passage from the arithmetic degrees to the required inequalities occurs in #raw("M35315.w292493"). These are references to the #link("https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html")[published mathematical source]. The proof below at length one is independent of this input.]

== Proof at length one <sec-length-one>

#thm([Reduction to integer divisibility],key:"length-one")[
  For $n=1$ the conclusion of #xr("global-vanishing") holds with a threshold depending only on $a,s,k$, and for all but finitely many primes for the given data.
]

#proof[
  Use exactly #xr("null-spaces") first over $QQ$, with $r_i=rho_i$ and $u^sharp=u$. The spaces $L_k$ and $P_(tau,<=gamma_j)$ within $L_k$ are coordinate subspaces of a fixed polynomial space. All products involved are of degree at most $k^2+k$ because a product of at most $k$ equations or $k$ copies of $u$ has degree at most $k^2$. Thus the entire construction takes place in a vector space of dimension bounded solely by $a,k$.

  We record the height issue explicitly. If a matrix of bounded dimensions has integral entries of height at most $H$, its rational kernel has an integral spanning set with entries of height at most $C(1+H)$ for a constant depending only on the dimensions. Indeed choose independent columns and rows with a nonzero maximal minor. Solve for each remaining column by Cramer's rule, multiplying through by the minor. Expanding determinants gives the bound. The zero matrix has the coordinate basis for its kernel.

  Start with the monomial generators, the powers $u_(j f)^(g_(j f))$ and the products of the $rho_i$ defining $cal(R)_k$. Their heights are at most $C(1+J slash B)$ by expanding bounded products. To form an intersection in #xr("null-spaces"), write a candidate as a linear combination of the allowed monomials, and for *each* $f$ equate it to a linear combination of the chosen generators of $M_(j f)$. Use the integral kernel construction for this simultaneous system, projecting its generators onto the candidate coefficients. The resulting integral polynomials span the rational intersection and come with integral expressions in every required list. They have height at most $C'(1+J slash B)$. The new list can be shortened by taking an independent subset. Iterating at most $s$ times leaves a bound of this form with a constant depending only on $a,s,k$.

  Induct on the rounds. For the new generators the expressions just constructed meet the hypotheses of #xr("integer-comparison"). The number of terms is bounded by some $L=L(a,k)$. Choose $B$ sufficiently large in terms of the constants that
  $ C'(1+J slash B)+log L < J slash k quad (J>=B). $
  The height margin gives vanishing at $z$. This proves the assertion over $QQ$ for the entire construction.

  Finally, every rational span and kernel used in this finite calculation agrees after reduction with its counterpart in characteristic $p$ outside finitely many primes. Exclude the divisors of the chosen nonzero minors, including those used in shortening the lists. The monomial cutoffs are independent of $p$ at length one. Thus the reductions of our vanishing integral generators span $cal(N)_s$ after extending scalars. We can also exclude the prime factors of $M$ and the primes up to $k$.
]

At greater length, even $X_0^(p^(n-1))$ has normalized weight one. There is no longer a fixed finite matrix whose reduction describes the linear calculation. Both its dimensions and the polynomials encoding carries vary with the prime. The integer argument explains the inequalities in the input, while the choice of prime at growing dimension is an additional arithmetic assertion.

== An explicit admissible scale <sec-explicit-scale>

Here is the threshold in #xr("global-vanishing"), written as a sequence of elementary functions for later estimates. This section can be skipped on a first reading. Write $ell(x)=floor(log_2 x)$ for positive integers. For positive integer arguments put
$ R(x)=2 floor(sqrt(ell(6x)+1))+3, quad
  v(n)=84n+94+max(n,2000), $
$ L(n,b)=((100 b^3)^200 dot 3^(100n^2))^(530 v(n)). $
Given $c,n,E$, write $R=R(c n)$ and set
$ A(c,n,E)=4 dot 2^(c(ell(n)+2)n^2 R^2)
    (128 n^3 R^2 (c n)^4 E^4)^(c n). $
For $a,s,n,k$ define
$ c=(2s+3)a, quad E=(2k+2)^(4s+12), $
$ D=(2k+2)^((4s+14)c n+10(s+2)), $
$ U(a,s,n,k)=(L(n,(D+1)A(c,n,E)^2)+1) D. $
Finally the threshold is
$ cal(B)(a,s,n,k)
   =(10^4 k^8 (U((4s+2)a,s,n,1000 k^8)+1))^2. $

The argument of $U$ has already changed both the dimension and the degree cutoff. Thus $c,E,D$ in its evaluation are to be computed with the new arguments. A larger threshold strengthens the hypotheses and may always be used.

#source[Compare $v$ with #raw("M54950.v533259"), $L$ with #raw("M12451.w257939"), $A$ with #raw("M67108.w885786") and $U$ with the composition of #raw("w262951") and #raw("w693083") there. The outside square is #raw("M09223.w935577"). The resulting function is #raw("M67108.w761092") applied to $L$.]

#problems[
#exercise([Why coprimality is imposed at the point])[
  Find two relatively prime polynomials over $QQ$ whose values have a large common factor on infinitely many integer points in two variables. Write the exact replacement for the product in #xr("integer-comparison") without coprimality.
]

#exercise([Effect of the lower cutoff])[
  For $n=2$ and the single relation $rho=X$ list all monomials in $cal(R)_1$. Determine the least power of $X_0$ which occurs there. Compare with the ordinary ideal of the zero jet.
]

#exercise([Two rounds])[
  At length one, suppose $F$ satisfies two different ideal membership tests with the same multiplier bound. Show by example that intersecting the two spaces of products can be larger than multiplying the intersection of the two spans by the multiplier space.
]
]
