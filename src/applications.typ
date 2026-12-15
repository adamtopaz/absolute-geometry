#import "style.typ": *

= Units, powers and first carries <ch-applications>

#intro[The reduced support in abc counts distinct primes. This simple fact has consequences in two directions. If the available primes are restricted, we get finiteness and a height bound. If the height grows, we are forced to find many primes of multiplicity one. We shall use them to detect a failure of the multiplicative lift at the second Witt digit.]

All deductions from abc in this chapter use #xr("abc-log") and hence the source input #xr("global-vanishing"). Write $K_delta$ for the constant of the inequality with exponent $1+delta$. For rational $delta>0$ it may be taken explicitly by #xr("abc-explicit").

== Units and perfect powers <sec-abc-units>

Let $S$ be a finite set of rational primes and $P_S=product_(p in S) p$. An $S$-unit is a nonzero rational number with zero valuation at every prime outside $S$.

#cor([The unit equation],key:"unit-equation")[
  For $S$-units $x,y$ with $x+y=1$,
  $ max(h(x),h(y))<=log K_delta+(1+delta)log P_S. $
  In particular the solutions form a finite, effectively enumerable set.
]

#proof[
  Clear a common positive denominator and cancel the common divisor. The three nonzero signed integers in the resulting relation are pairwise coprime. Their absolute values, after a permutation, give $a+b=c$ with $c$ the largest. All prime factors lie in $S$. The heights of $x,y$ are bounded by $log c$, and the radical divides $P_S$. This proves the bound. For an integer search bound take $delta=1$.
]

#prop([Gaps between powers],key:"power-gaps")[
  Suppose $u,v>=2$ are coprime, $M=u^r>v^s$, and $r,s>=2$. Then
  $ u^r-v^s >= K_delta^(-1 slash (1+delta))
    M^(1 slash (1+delta)-1 slash r-1 slash s). $
]

#proof[
  Apply abc to $v^s+(u^r-v^s)=u^r$ and use
  $ rad(u v(u^r-v^s))<=M^(1 slash r+1 slash s)(u^r-v^s). $
]

#thm([The Fermat–Catalan inequality],key:"fermat-catalan")[
  Let $A+B=C$ be a primitive positive triple in which $A=u^r$, $B=v^s$, $C=w^t$ with $r,s,t>=2$ and
  $ 1 slash r+1 slash s+1 slash t<1. $
  Then $C<=K_(1 slash 82)^84$. In particular only finitely many such triples of *values* occur, even when the exponents vary.
]

#proof[
  The sum of the three reciprocals is at most $41 slash 42$. To see this order the exponents increasingly. When the two smallest are $2,3$, the third is at least seven. For $2,4$ it is at least five. If the first is two and the second at least five, the sum is at most $9 slash 10$. If all are at least three, the sum is at most $1 slash 3+1 slash 3+1 slash 4$. The pair $2,2$ is excluded.

  Therefore $rad(A B C)<=u v w<=C^(41 slash 42)$. Apply abc with $delta=1 slash 82$ and use
  $ 1-(1+1 slash 82) frac(41,42)=frac(1,84). $
]

The distinction between exponents and values matters when a base is one. For bases all at least two, each exponent is bounded by $log_2 C$ as well.

== Simple prime divisors <sec-simple-primes>

For a positive integer $M$ put
$ U(M)=product_(v_p (M)=1) p, quad V(M)=M slash U(M). $
Every prime in $V(M)$ occurs at least twice, so
$ rad(M)<=U(M) V(M)^(1 slash 2)=M V(M)^(-1 slash 2). $

#lem([The repeated part of a difference],key:"repeated-powers")[
  Fix coprime integers $a>b>=1$. As $n$ tends to infinity,
  $ log V(a^n-b^n)=o(n), quad log U(a^n-b^n)=n log a+o(n). $
]

#proof[
  Put $M=a^n-b^n$. Apply #xr("abc-log") to $b^n+M=a^n$. For any fixed integer $j>=2$ and all large $n$,
  $ (1-1 slash j)n log a
     < log rad(a b)+n log a-frac(1,2) log V(M). $
  Divide by $n$, let $n$ tend to infinity, then let $j$ tend to infinity. The second assertion follows from $log M=n log a+o(1)$.
]

#defn([Primitive simple divisor],key:"primitive-simple")[
  A prime $p$ is a primitive simple divisor at index $n$ if $v_p (a^n-b^n)=1$ and the order of $a slash b$ in $FF_p^times$ is exactly $n$.
]

We ask how often such a prime occurs. The next two facts are elementary. Write $Phi_n (A,B)$ for the homogeneous cyclotomic polynomial, $phi$ for Euler's totient function and $mu$ for the Möbius function.

#lem([Size of a cyclotomic factor],key:"cyclotomic-size")[
  With $a,b$ fixed as above,
  $ log Phi_n (a,b)=phi(n)log a+bigO_(a,b) (1). $
  Moreover for $n>2$, if $p$ divides $Phi_n (a,b)$ and the order of $a slash b$ modulo $p$ is smaller than $n$, then $p$ divides $n$.
]

#proof[
  By Möbius inversion the error in the logarithmic formula is
  $ sum_(d ∣ n) mu(n slash d) log(1-(b slash a)^d). $
  It is bounded in absolute value by the convergent series obtained by summing the absolute logarithms over all positive $d$. Every prime divisor of the factor is prime to $a b$. When $p$ does not divide $n$, the polynomial $T^n-1$ is separable modulo $p$. Its cyclotomic factors have no common root. A root of $Phi_n (T,1)$ therefore has exact order $n$.
]

#lem([Small totients are sparse],key:"totient-sparse")[
  There is an absolute constant $C$ such that for $X>=1$ and any $eta>0$,
  $ card braces(n<=X:phi(n)<=eta n)<=C eta X. $
  Here the count is over positive integers.
]

#proof[
  Expand the product $n slash phi(n)=product_(p ∣ n)(1+1 slash (p-1))$. Averaging over $n<=X$ bounds the sum of these ratios by
  $ X sum_(d>=1) frac(mu(d)^2,d phi(d))
    =X product_p (1+frac(1,p(p-1))). $
  The product converges by comparison with the sum of $p^(-2)$. Each exceptional $n$ contributes at least $1 slash eta$.
]

#thm([Orders of primitive simple divisors],key:"simple-orders")[
  For fixed coprime integers $a>b>=1$, the indices admitting a primitive simple divisor have natural density one.
]

#proof[
  If there is no such prime at $n>2$, the part of $Phi_n (a,b)$ supported on primes occurring to higher multiplicity in $a^n-b^n$ divides $V(a^n-b^n)$. Every remaining prime occurs once and divides $n$ by #xr("cyclotomic-size"). It follows that
  $ phi(n) log a <= log V(a^n-b^n)+log n+bigO_(a,b) (1). $
  By #xr("repeated-powers") the right side is $o(n)$. Thus for any fixed $eta>0$, all sufficiently large exceptional indices have $phi(n)<=eta n$. Their upper density is at most $C eta$ by #xr("totient-sparse"). Let $eta$ decrease to zero.
]

== A first-order obstruction at many primes <sec-wieferich>

For $p$ odd and $p ∤ a b$, call $p$ non-Wieferich for $x=a slash b$ if $x^(p-1)!=1$ in $(ZZ slash p^2 ZZ)^times$. Write $j_2 (x)$ for the image of $x$ in $W_2 (FF_p)$, defined since the denominator is a unit.

#prop([The second digit],key:"second-digit")[
  The following conditions are equivalent.
  + $p$ is non-Wieferich for $x$.
  + $j_2 (x)$ differs from the Teichmüller lift of its reduction.
  + The first correction $(x-x^p) slash p mod p$ is nonzero.
]

#proof[
  The Teichmüller representative is the unique lift of a nonzero residue satisfying $T^(p-1)=1$. Indeed the derivative is a unit, so the linear congruence for the next digit has a unique solution. As $x^p$ reduces to $x$ and $(x^p)^(p-1) equiv 1 mod p^2$ by Fermat's theorem and the binomial theorem, it is this lift. The difference of the two representatives is $p$ times the indicated correction. In $W_2 (FF_p)$ this is precisely the second digit in the decomposition $[x_0]+V[x_1]$.
]

#cor([Many nonzero corrections],key:"nonwieferich")[
  For $x=a slash b$ as above and fixed $d>=1$, the number of odd non-Wieferich primes $p<=X$ for $x$ with $p equiv 1 mod d$ is at least
  $ (1-o(1)) frac(log X,d log a). $
]

#proof[
  For each $n>2$ divisible by $d$ with $n<=log X slash log a$ and admitting a primitive simple divisor, choose one such $p$. Then $p<=a^n-b^n<=X$ and $n ∣ p-1$. The primes chosen for different indices are distinct. Since $x^n=1+p u$ with $u$ a $p$-adic unit, raising this to $(p-1) slash n$, prime to $p$, gives a nontrivial value modulo $p^2$. Use #xr("simple-orders") and count multiples of $d$.
]

Thus a global bound on reduced supports forces the first arithmetic correction to be visible at many places. The second digit in a *sum* of multiplicative representatives is governed by #xr("first-carry"). For a single rational unit we have instead tested whether its global lift agrees with its local multiplicative representative.

#source[For the classical argument of Silverman and the use of cyclotomic polynomials in arithmetic progressions see #link("https://mrammurty-ai.github.io/Wieferich.pdf")[Graves and Murty, _The abc conjecture and non-Wieferich primes in arithmetic progressions_]. Here we use the average of $n slash phi(n)$ to obtain an assertion about the density of indices.]

#problems[
#exercise([A coefficient in the unit equation])[
  Give an effective bound for $x,y$ satisfying $u x+v y=1$ with $u,v$ fixed nonzero rationals and $x,y$ rational $S$-units. Track which primes have to be added to $S$.
]

#exercise([The error on the exceptional set])[
  Use #xr("abc-logloglog") to show that the number of exceptional indices in #xr("simple-orders") up to $X$ is $bigO_(a,b) (X slash log log log X)$. Separate the indices below $sqrt(X)$ before using the height-dependent estimate.
]

#exercise([Relative corrections])[
  Write the correction for $a slash b$ in terms of the two corrections for $a,b$. Check the formula by Witt multiplication and by expanding $(a slash b)^p$.
]
]
