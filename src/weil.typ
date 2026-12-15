#import "style.typ": *

= The square of a curve over a finite field <ch-weil>

#intro[On the ordinary square of a curve, the diagonal and graphs of powers of Frobenius have two numerical properties. They count rational points by intersections, and their parts of degree zero lie in a negative semidefinite space. It takes both properties to obtain a square-root estimate. We prove the argument here to identify what an arithmetic substitute must accomplish.]

== Graphs and the two projections <sec-weil-graphs>

Let $C$ be a smooth projective geometrically connected curve of genus $g$ over $FF_q$. On the base change to $k=overline(FF)_q$ write $S=C_k times_k C_k$. Choose $P in C(k)$ and put
$ H=C_k times braces(P), quad V=braces(P) times C_k. $
They have square zero and $H dot V=1$. Write $Gamma_f$ for the graph of a finite morphism $f:C_k arrow.r C_k$ of degree $d$. Then
$ Gamma_f dot V=1, quad Gamma_f dot H=d, quad
  Gamma_f^2=d(2-2g). $

#proof(what:[Verification])[
  Pull back $V$ and $H$ along the graph embedding. One gives the chosen point, the other its scheme-theoretic inverse image under $f$. For the self-intersection the normal bundle of the graph is $f^* T_(C_k)$, since the quotient of $T_(C_k) ⊕ f^* T_(C_k)$ by $(u,dif f(u))$ is $f^* T_(C_k)$. Its degree is the last number displayed. The same computation for a constant section gives the self-intersections of the fibers.
]

Let $F$ be the base change of the $q$-power Frobenius morphism over $FF_q$. Write $Gamma_n=Gamma_(F^n)$ and $Delta=Gamma_0$. Then $F^n$ has degree $q^n$. For example at a geometric point the pullback of a local parameter at its image has order $q^n$, and the map is bijective on geometric points. For $n>=1$,
$ Delta dot Gamma_n = N_n := card C(FF_(q^n)). $
Indeed the fixed geometric points are exactly the indicated rational points, and every intersection is transverse because $dif F^n=0$.

For a divisor $D$ remove the two degrees by setting
$ D^circ=D-(D dot V)H-(D dot H)V. $
This is orthogonal to both fibers. Its intersection with another such corrected divisor is
$ D^circ dot E^circ
    =D dot E-(D dot V)(E dot H)-(D dot H)(E dot V). $

== Negativity from sections <sec-weil-negativity>

We recall only the cohomological facts needed for the argument. On a smooth projective curve, a line bundle of degree $a$ has Euler characteristic $a+1-g$ and has at most $max(0,a+1)$ independent sections. The second assertion follows by imposing successive vanishing at points until the degree is negative. On a smooth projective surface Serre duality gives $h^2 (ox_S (D))=h^0 (ox_S (K_S-D))$. We use $h^i$ for the dimension of cohomology.

#lem([A uniform section bound],key:"fiber-section-bound")[
  The dimension $h^0 (ox_S (D))$ is bounded in terms of the two integers $a=D dot H$ and $b=D dot V$. One may take $max(0,a+1) max(0,b+1)$.
]

#proof[
  If $a$ or $b$ is negative there is no effective representative. Restriction to a general fiber in the corresponding family would give an effective divisor of negative degree. Otherwise restrict successively along $H$ in the exact sequences for $D-i H$, $0<=i<=b$. Each restriction has degree $a$ on $H$, and after $b+1$ subtractions the degree against $V$ is negative. Sum the bounds on sections.
]

#prop([Negativity on corrected graphs],key:"curve-negativity")[
  On the real span of the corrected graphs the intersection form is negative semidefinite.
]

#proof[
  First take an integral linear combination $D$ of graphs and fibers with both degrees zero. The previous lemma bounds $h^0 (n D)$ independently of the integer $n$, and by duality bounds $h^2 (n D)$ as well. In particular $chi(ox_S (n D))$ is bounded above.

  For completeness, its quadratic term can be obtained using only Riemann–Roch on curves. If $E$ is one of the smooth graph or fiber divisors and $A$ is any divisor on $S$, restriction gives
  $ chi(ox_S (A+E))-chi(ox_S (A))
     = A dot E+E^2+1-g(E). $
  Subtracting $E$ gives the corresponding increment $-A dot E+g(E)-1$. Express $D$ as a fixed sum of signed such curves. Add them one by one starting at $A=n D$. The terms that depend on $n$ add to $n D^2$ and the others are constant. Summing this recurrence gives
  $ chi(ox_S (n D))=frac(1,2)n^2 D^2+bigO(n). $
  Thus $D^2<=0$. Clear denominators and pass to real coefficients by continuity on each finite span.
]

#thm([The Hasse–Weil bound],key:"curve-RH-bound")[
  For every integer $n>=1$,
  $ abs(N_n-q^n-1)<=2g q^(n slash 2). $
]

#proof[
  The negative of the intersection form on #xr("curve-negativity") satisfies Cauchy–Schwarz, by applying nonnegativity to a linear combination of two vectors. The corrected squares are $-2g$ for the diagonal and $-2g q^n$ for $Gamma_n$. Their pairing is $N_n-q^n-1$. This gives the claim including $g=0$.
]

#cor([A positive sequence],key:"curve-kernel")[
  Put $a_0=2g$ and $a_n=(q^n+1-N_n) q^(-n slash 2)$ for $n>=1$. For arbitrary complex $z_0,dots,z_m$,
  $ sum_(i,j=0)^m z_i overline(z_j) a_(abs(i-j)) >=0. $
]

#proof[
  If $i<j$ the equalizer of $F^i$ and $F^j$ is the inverse image by $F^i$ of the fixed scheme of $F^(j-i)$. It therefore has length $q^i N_(j-i)$. This uses flatness of a finite map of smooth curves, or the local parameter calculation above. It follows that the matrix in the sum is the Gram matrix of $q^(-i slash 2) Gamma_i^circ$ for the negative intersection pairing. Complexify the form.
]

== From counts to reciprocal roots <sec-curve-functional>

The rest of the proof makes precise the word “hypothesis” for curves. For a closed point $P$ of the original curve write $d_P=[k(P):FF_q]$. The generating series of effective rational divisors is
$ Z_C (T)= sum_(m>=0) A_m T^m
    = product_P (1-T^(d_P))^(-1)
    = exp(sum_(n>=1) frac(N_n,n) T^n). $
The first equality with the product is unique factorization of divisors. The last follows from $N_n=sum_(d_P | n) d_P$, by expanding the formal logarithm. There are finitely many closed points of each bounded degree.

#lem([The numerator],key:"curve-numerator")[
  There is a polynomial $P_C$ of degree $2g$ and constant coefficient one such that
  $ Z_C (T)=frac(P_C (T),(1-T)(1-q T)), quad
    P_C (T)=q^g T^(2g) P_C (1 slash (q T)). $
]

#proof[
  By #xr("curve-RH-bound") there exist points over $FF_(q^n)$ for every sufficiently large $n$. Each gives an effective rational divisor of degree $n$ by summing over the $n$ Frobenius iterates with multiplicity. Subtracting two such divisors in consecutive degrees gives a rational divisor of degree one. Thus the rational divisor classes of every degree are in bijection by translation. There are finitely many of degree $g$ because each has an effective representative by Riemann–Roch. Denote their common number by $h$.

  Put $A_m=0$ for $m<0$. For a divisor $D$ of degree $m$ the number of effective divisors in its class is $(q^(l(D))-1) slash (q-1)$ where $l(D)=dimm H^0 (C,ox_C (D))$. Pair $D$ with $K_C-D$. Riemann–Roch gives $l(D)-l(K_C-D)=m+1-g$, so for every integer $m$
  $ A_m = q^(m+1-g) A_(2g-2-m) + h frac(q^(m+1-g)-1,q-1). $
  Put $b_m=A_m-(q+1)A_(m-1)+q A_(m-2)$. The explicit last term of the recurrence is killed by this second difference. Substitution gives
  $ b_m = q^(m-g) b_(2g-m). $
  Since $b_m=0$ for $m<0$ and $b_0=1$, the polynomial $sum b_m T^m$ has precisely the asserted properties.
]

#thm([Riemann hypothesis for curves],key:"rh-curves")[
  Every complex root of $P_C$ has absolute value $q^(-1 slash 2)$.
]

#proof[
  In the power series ring
  $ P_C (T)=exp(sum_(n>=1) frac(N_n-1-q^n,n) T^n). $
  By #xr("curve-RH-bound") the series in the exponential converges absolutely in $abs(T)<q^(-1 slash 2)$. The polynomial has no zeros there. The functional equation of #xr("curve-numerator") excludes zeros outside the circle as well.
]

#source[For the geometric proof compare #link("https://www.math.columbia.edu/~calebji/RH-curves.pdf")[Ji, _The Weil Conjectures for Curves_] and the discussion in #link("https://www.its.caltech.edu/~matilde/WeilProofAdelesClassSpace.pdf")[Connes, Consani and Marcolli]. The section bound isolates the needed special case of the index theorem.]

== What survives on the absolute square? <sec-square-contrast>

Over the field $FF_q$ the square in this chapter is an ordinary *relative* product. It is preserved by the embedding of #xr("ch-charts"). The useful features were a global Frobenius endomorphism, a diagonal divisor, and a positivity theorem after removing the two degrees.

On the absolute square of $Spec ZZ$, the corresponding diagrams behave differently. #xr("ch-square") shows that the diagonal has dense image in the underlying topological space. It cannot define a closed effective Cartier divisor in the usual topology there. Also the only ordinary endomorphism of $Spec ZZ$ is the identity. In #xr("ch-cycles") we obtained powers as correspondences and proved that their intersections recover the local factors. A proof of the estimate required in #xr("finite-zeta") still needs a quantitative input. The curve argument explains why counting the same points is only one part of that task.

#problems[

#exercise([A torus of frequencies])[
  Write $P_C (T)=product_(i=1)^(2g) (1-alpha_i T)$ over $CC$. Derive $a_n=sum_i (alpha_i slash sqrt(q))^n$. Recover #xr("curve-kernel") from the root theorem and explain why the converse needs a rationality assertion.
]

#exercise([The projective line])[
  Identify the class of $Gamma_n$ in $Pic(bb(P)^1 times bb(P)^1)$ and check directly that its corrected class is zero. Recover the zeta function by counting effective divisors.
]

#exercise([Different curves])[
  Replace the square by $C times C'$ for two smooth projective curves. Prove the analogous negativity statement for combinations of graphs of nonconstant maps $C arrow.r C'$ and the two fibers. Give a bound for the coincidence degree of two distinct such maps.
]
]
