#import "style.typ": *

= Interpolation at integral jets <ch-interpolation>

#intro[The jet of an integer lies on a very thin set in a space of many digits. Ordinary polynomial interpolation cannot be applied to those digits as if they varied independently. There is a replacement. If we ask about contact to positive order, a small box of integers detects every jet polynomial of suitably bounded weight. Its size will be independent of the prime.]

== A zero estimate <sec-grid-zero>

As before, $j_n (a)$ denotes the jet of the integer $a$, and we use the same notation for tuples. This is the image of $a$ under the unital ring map to $W_n (k)$. It can differ from the Teichmüller representative $[a mod p]$. Write $nu_y$ for the order of #xr("contact-order") with ordinary normalized weights.

#thm([A box of translates],key:"grid-zero")[
  Let $d,n,M$ be positive integers. Set
  $ B(d,n,M)=(n-1)! (2 n d M+1)^n. $
  Suppose $p>B(d,n,M)$ and $theta>0$. Let $Q$ be a polynomial on $d$ Witt vectors of length $n$ over a field $k$ of characteristic $p$, with $|Q|_w<=M theta$. If
  $ nu_(j_n (a)) (Q)>theta quad
    "for every" a in braces(0,dots,B(d,n,M))^d, $
  then $Q=0$.
]

#proof[
  Extend $k$ to an algebraic closure. Start with $d=1$ and suppose $Q!=0$. Put $m=n-1$, $P=p^m$ and $b=2n M+1$. By finiteness of the box we can choose positive integers $l,delta$ such that
  $ theta < frac(2n delta,l) < min_a nu_(j_n (a)) (Q). $
  This simple approximation lets us work entirely with integer parameters. The polynomial $Q^l$ has normalized weight at most $Gamma=2n M delta$ and order exceeding $2n delta$ at every indicated translate. We have $Gamma+1<=b delta$ and $p>m! b^n$.

  By #xr("eliminate-iterate") applied to $Q^l$, there is a nonzero polynomial $R$ in the first digit alone, with
  $ R in E_((2m+1)delta) (Q^l)^rho, quad
    |R|_w <= Gamma m! b^m rho <= B(1,n,M) delta rho $
  for some $rho>=1$. At each translate the maximal ideal contains $E_(2n delta) (Q^l)$, so #xr("derivative-iteration") gives order strictly greater than $rho delta$ for $R$. For a polynomial in the first digit this order is ordinary root multiplicity divided by $P$. The $B(1,n,M)+1$ first digits are distinct. Each root has multiplicity greater than $P rho delta$ while the ordinary degree is at most $B(1,n,M)P rho delta$. This is impossible.

  For $d$ blocks begin with a nonzero monomial of $Q$. Freeze its exponents outside the first block and extract their coefficient, a nonzero polynomial in that block. Its weight is at most
  $ M theta=(d M)(theta slash d). $
  The one-block assertion gives a translation by an integer between zero and $B(1,n,d M)=B(d,n,M)$ after which this coefficient has a monomial of weight at most $theta slash d$. Thus the translated polynomial has a nonzero monomial with that bound in its first block.

  Repeat with the next block, freezing the exponents of the newly found monomial outside the block being treated. Translation in one block commutes with coefficient extraction in all others, and never increases the maximum weight. At the end there is a translate in the box having a nonzero monomial of total weight at most $theta$. This proves the assertion by contradiction.
]

One may choose arbitrary Witt points with distinct first digits in place of the one-dimensional grid, and use the corresponding product grids. It is the arithmetic use of the result that favors integer translations.

== Polynomial families and unequal depths <sec-family-interpolation>

Let $Xi=(Xi_i)$ be a tuple of integral polynomials in $d$ variables of degrees at most $e$. The output vectors may have different lengths $n_i<=n$. To maintain the normalized weights, use the morphism
$ Psi_i (X)=F^(n-n_i) (Xi_i (X)) in W_(n_i), $
where the evaluation on the right first takes place at length $n$. Here $F$ is Witt Frobenius with truncation. On digit $j$ this raises the value to $p^(n-n_i)$. It fixes the corresponding digits of an integer. Consequently
$ Psi_i (j_n (a))=j_(n_i) (Xi_i (a)). $

#lem([Weight comparison],key:"family-weight")[
  If $H$ has normalized weight at most $N$, then $|H compose Psi|_w<=e N$. At any point $x$ one also has
  $ nu_x (H compose Psi)>=nu_(Psi(x)) (H). $
]

#proof[
  By #xr("jet-homogeneous"), digit $j$ of $Xi_i$ has weight at most $e p^(j+1-n)$. Raising to the indicated power gives $e p^(j+1-n_i)$, as required. For the order assertion expand $Xi_i (x+_W Y)-Xi_i (x)$ as a polynomial on Witt vectors. Every term has at least one increment. By the proof of #xr("contact-order") its digit $j$ has minimum weight at least $p^(j+1-n)$, hence at least $p^(j+1-n_i)$ after Frobenius. Substitute these differences into the Taylor expansion of $H$.
]

For a subset $T$ of output indices write $nu_(T,y)$ for the least Taylor weight when we count only the increments in the indicated blocks. In particular $nu_(T,y) (H)>0$ means the restriction to the fiber on which those blocks are fixed at $y$ vanishes identically.

#thm([Propagation along a polynomial family],key:"family-propagation")[
  Keep the notation of #xr("grid-zero") and take $theta'>=0$. Suppose $|Q|_w<=N$ on the output space and $e N<=M theta$. If
  $ nu_(T,Psi(j_n (a))) (Q)>theta'+theta $
  throughout the box, then
  $ nu_(T,Psi(x)) (Q)>theta' $
  for every $x$ in the input jet space, also over field extensions. In particular this holds at the jets of all integer inputs.
]

#proof[
  Let $I$ be any multi-index of $T$-weight at most $theta'$. The same coefficient argument as in #xr("derivative-iteration"), applied to the partial weights, shows at each of the specified output points that $D_I Q$ has $T$-order greater than $theta$. Its ordinary order is at least as large. Since $|D_I Q|_w<=N$, #xr("family-weight") and #xr("grid-zero") give
  $ (D_I Q) compose Psi=0 $
  as an identity of polynomials. The vanishing of all these coefficients at any $x$ gives the desired assertion.
]

#cor([Finite determination of linear conditions],key:"interpolation-dual")[
  In the dual of the space of output polynomials of weight at most $N$, the Taylor functionals of $T$-weight at most $theta'$ at all integer inputs in this family lie in the span of the functionals of $T$-weight at most $theta'+theta$ at the box of inputs.
]

#proof[
  By #xr("family-propagation") the common kernel of the second family is contained in that of the first. Take annihilators in the finite-dimensional space.
]

For example, the first digit in an output vector of length one has weight one. If it is obtained from an input vector of length $n$ by reduction alone, its weight drops to $p^(1-n)$. Frobenius restores weight one without changing the function on integer inputs. This is why propagation to *all* geometric points concerns the morphism $Psi$ with its Frobenius twists.

#source[The box bound and the two interpolation assertions are #raw("M18430.w892680"), #raw("w756646") and #raw("w158538") in project 11. The source uses the Frobenius adjustment #raw("M04901.w596062") and proves the propagation statement for integral inputs in #raw("M85002.w550384").]

#problems[
#exercise([Length one])[
  Prove #xr("grid-zero") for $n=1$ with a grid of $M+1$ points in each coordinate by induction on the number of variables, using the sum of multiplicities on a grid. Compare the two bounds.
]

#exercise([An invisible polynomial])[
  In a single length-two block the polynomial $X_0^p-X_0$ vanishes on every integral jet. Compute its normalized weight and order at each such point. Why does it cause no contradiction to the box estimate?
]

#exercise([A nonreduced test])[
  With one input of length two and an output of length one take $Xi(X)=X$. Compare the two candidate morphisms, with and without Frobenius, on $k[epsilon] slash (epsilon^2)$. Identify the failure of the order bound for the untwisted choice.
]
]
