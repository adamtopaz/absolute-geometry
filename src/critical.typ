#import "style.typ": *

= The critical line <ch-critical>

#intro[How can an inequality in one direction force zeros to lie on a line? A finite arithmetic estimate will bound the _increase_ of a smoothed prime sum. Telescoping to infinity gives a lower bound. For a general number field, a second lower bound comes from the points of a finite Galois set moved by Frobenius. Together they reduce the obstruction from real zeros to a question about the rational zeta function.]

#thm([Dedekind zeta functions],key:"erh")[
  Assume the finite prime estimate in #xr("finite-zeta"). For every number field $K$ there is an entire function $Z_K$ agreeing with $(s-1) zeta_K (s)$ for $re s>1$. Every zero of $Z_K$ in $re s>0$ has $re s=1 slash 2$. In particular the assertion for $K=QQ$ is the Riemann hypothesis.
]

We separate the argument at a finite inequality. Its statement involves a polynomial, a logarithm, a sum over a bounded set of primes and arithmetic Frobenius. Everything from that inequality to the location of the zeros will be proved here using the classical continuation and functional equation, elementary algebraic number theory and Fourier analysis.

== The finite input <sec-weights>

Fix a finite Galois extension $L slash QQ$, put $G=Galois(L slash QQ)$ and write $d=abs(G)$. If $p$ is unramified, give the prime ideals $frak(p)$ of $L$ above $p$ the uniform probability measure. The map
$ frak(p) |-> Fr_frak(p) in G $
uses arithmetic Frobenius, acting by the $p$-th power on the residue field. Let $w_sigma (p)$ be the probability that its value is $sigma$. Put $w_sigma (p)=0$ at ramified primes. For unramified $p$, conjugation makes this the uniform law on a conjugacy class. A prime $q$ is completely split and unramified precisely when $w_1 (q)=1$.

For $u_+ = max(u,0)$ define
$ H(y) = integral_0^y (1-(1-u)_+^4)/u dif u, quad y>0. $
The value of the integrand at zero can be taken to be $4$. In this chapter $H$ denotes this kernel, and we write entropy explicitly when needed.

#imp([Finite prime estimate],key:"finite-zeta")[
  For each $L$ there are integers $A>=1$ and $N>=1$ with the following property. Fix an integer $B>A$. For all sufficiently large integers $m$ and all unramified completely split primes $q$ with
  $ m^(2A-1) <= q <= m^(2B), $
  there is a real $rho$ between $q(1-6 slash m)$ and $q(1-4 slash m)$ such that, for every $sigma in G$,
  $ sum_(p <= (q m^2)^2) w_sigma (p) log p
    (H(m^2 slash p)/m^2 - H(rho m^2 slash p)/(rho m^2))
    <= 4/d log q + C_(L,B) (log m)^N/m. $
  Here and throughout this chapter, the index $p$ runs over rational primes.
]

#proof(what:[Deduction from the source])[
  In the zeros project, take the arithmetic structure in #raw("M26845.w257672"). By #raw("M66326.w991270") it supplies the hypothesis #raw("w135404") for $L$. The first four lines of the proof in #raw("M13249.w528948") and its last two lines supply the other five hypotheses of #raw("M56340.w621260"). That theorem gives fixed $c,c',c_0,c_H$ and a constant $C$.

  Apply #raw("M14558.w564197") with those four integers. It gives $A$, and for each $B$ a bound $D$ such that the indicated $m,q$ admit data $P$ with $2<=ell<=D log m$. Take $rho=exp(r eta)$. Here $r$ and $eta$ are the step count and mesh in $P$. The interval for $rho$ is the field #raw("w497348") of $P$. The data have already been chosen before $sigma$ is specified. Apply #raw("w621260") with them and use #raw("M62381.w639770") to identify the cardinality of the integral basis with $d$. Take $N=2c+8$ and $C_(L,B) = abs(C) abs(D)^N$. The floor in the finite sum leaves its prime indices unchanged.
]

#source[In this chapter the prefix for each file is #raw("project-zeros/src/P/"). The functions are #raw("M29208.w761053"), #raw("M29208.w844987") and #raw("M40988.w873176"). The source proceeds through #raw("M62381.w525077"), #raw("M13249.w442776") and its analytic dependencies. We take a different route after the finite estimate. The power of the logarithm may be large. Preserving the factor $1 slash m$ is decisive.]
== A kernel with no invisible frequencies <sec-kernel>

The cancellation in the estimate can be built into a single absolutely convergent prime sum. Put
$ k(y)=4-H(y)/y = 4 integral_0^1 integral_0^1 [1-(1-u v y)_+^3] dif u dif v. $
Indeed, write the quotient $(1-(1-t)_+^4) slash t$ as $4 integral_0^1 (1-u t)_+^3 dif u$ and average over $0<=t<=y$. Direct integration gives
$ k(y)=cases(
 3y-4/3 y^2+1/4 y^3 & 0<y<=1,
 4-(log y + 25 slash 12)/y & y>=1.
) $
In particular $k$ is increasing and bounded. The constant $4$ in its definition is forced if we want a convergent prime sum at fixed scale.

#lem([Mellin transform],key:"kernel-transform")[
  For $0 < re z < 1$ one has
  $ calK(z) := integral_0^oo k(y)y^(-z) (dif y)/y =
    24/(z(1+z)^2 (1-z)(2-z)(3-z)). $
  Its meromorphic continuation has no zero and has residue $4$ at zero.
]

#proof[
  Absolute convergence follows from $k(y) = bigO(min(y,1))$. Use the double integral, then put $t=u v y$. The integrals of $(u v)^z$ supply the two factors $(1+z)^(-1)$. Integration by parts gives
  $ integral_0^oo [1-(1-t)_+^3]t^(-z) (dif t)/t
   = 3/z integral_0^1 (1-t)^2 t^(-z) dif t
   = 6/(z(1-z)(2-z)(3-z)). $
  The endpoint terms vanish in the given strip. Multiplication by $4 slash (1+z)^2$ proves the claim.
]

Given any bounded prime weights $a(p)$ and $b in RR$ put
$ S_a (x) = sum_p a(p) (log p)/p k(x slash p), quad
  F_(a,b)(x) = S_a (x) - 4 b log x. $
We need control uniform in the entire multiplicative range of $x$.

#lem([Control of the tails],key:"kernel-tails")[
  Suppose $abs(a(p))<=M$. The series for $S_a$ and its logarithmic derivative operator $x dif slash dif x$ applied termwise converge locally uniformly for $x>0$. Writing $dot(S)_a = x S'_a$, we have
  $ abs(S_a (x)) << M x, quad abs(dot(S)_a (x)) << M. $
  Terms with $p>Z>=x$ contribute $bigO(M x slash Z)$ to either sum. For $R>=2$ the contribution to $dot(S)_a (x)$ from $p<=x slash R$ is $bigO(M (1+log R) slash R)$.
]

#proof[
  The estimate $theta(Y)=sum_(p<=Y) log p << Y$ follows from $theta(2n)-theta(n)<=log binom(2n,n)<=2n log 2$ and dyadic summation. It implies $sum_(p>Z)(log p) slash p^2 << 1 slash Z$ by the same subdivision. Use $k(y)<=C y$ and $0<=y k'(y)<=C y$ for all $y>0$. For $y>=1$ the exact formula gives $y k'(y)=(log y+13 slash 12) slash y$. In
  $ x slash (2^(j+1) R)<p<=x slash (2^j R), quad j>=0, $
  the contribution to the derivative is therefore at most a constant times $M (1+j+log R) slash (2^j R)$. Sum the geometric series. Taking $R=1$ in the same argument and adding the upper tail gives the uniform bound.
]

In particular $S_a (e^t)$ is Lipschitz in $t$, even when the weights are signed. For fixed $p$, the difference $k(y slash p)-k(x slash p)$ for $y>=x$ is $bigO_p ((1+log x) slash x)$ as $x$ tends to infinity.

== From a finite sum to a difference <sec-increase>

#prop([One-sided control],key:"jump")[
  Take $A,N$ as in #xr("finite-zeta"). Let $x$ be sufficiently large and $q$ any completely split unramified prime in $[x^A,x^(A+1)]$. Then
  $ F_(w_sigma,1 slash d)(q x) - F_(w_sigma,1 slash d)(x)
    <= C_L x^(-1 slash 2) (log x)^N $
  simultaneously for all $sigma in G$.
]

#proof[
  Put $m=ceil(sqrt(x))$ and $B=A+1$. We have $q<=m^(2B)$ and $m^(2A-1)<=2^(2A-1)x^(A-1 slash 2)<=q$ for large $x$. Write $X=m^2$ and $Y=rho m^2$. The expression inside parentheses in the prime sum is exactly
  $ (k(Y slash p)-k(X slash p))/p. $
  Extending the sum to all primes costs $bigO(1 slash (q m^2))$ by #xr("kernel-tails"). Since $log(X slash x)$ and $log(Y slash (q x))$ are $bigO(1 slash m)$, the same lemma allows the change of endpoints at that cost. Subtract $4(log q) slash d$ and absorb the smaller errors.
]

The proof of #xr("jump") only uses the existence of a suitable $rho$ for each $sigma$ separately. The uniform choice in the source is stronger. The sign of the inequality will matter throughout the rest of the proof.
== Fixed points and moving points <sec-moved>

For an intermediate field $K$, let $n=[K:QQ]$ and let $a_K (p)$ be the number of prime ideals of $K$ of norm $p$. Abbreviate $F_K=F_(a_K,1)$. We use the transitive $G$-set $E=Hom_QQ (K,L)$ and put
$ c(sigma)=abs(E^sigma), quad c^*(sigma)=n-c(sigma). $
The first counts fixed points, the second moving points. Both are nonnegative, though only the first need be a permutation character.

#lem([Two upper bounds],key:"moved")[
  For $x,q$ in #xr("jump") put $eps(x)=x^(-1 slash 2)(log x)^N$. We have
  $ F_K (q x)-F_K (x) &<= C eps(x), \
  (n F_QQ-F_K)(q x)-(n F_QQ-F_K)(x) &<= C eps(x). $
]

#proof[
  Away from ramification in $L$,
  $ a_K (p)=sum_(sigma in G) c(sigma) w_sigma (p), quad
    n-a_K (p) = sum_(sigma in G)c^*(sigma) w_sigma (p). $
  Indeed, for a chosen prime of $L$ above $p$, the decomposition group is generated by Frobenius. Its orbits on $G slash Galois(L slash K)$ correspond to primes of $K$ above $p$, with orbit lengths the residue degrees. To see the lengths, take a coset $g Galois(L slash K)$, intersect the decomposition group with its stabilizer and use multiplicativity of residue degrees for $L slash g(K) slash QQ$. Since $p$ is unramified, these group orders are the corresponding residue degrees. Both counts are class functions, so averaging gives the identities.

  Double counting the pairs $(sigma,e)$ with $sigma e=e$ gives $sum_sigma c(sigma)=d$ and $sum_sigma c^*(sigma)=(n-1)d$. Thus the logarithms in the two differences have exactly the right coefficients. The primes ramified in $L$ give a finite correction of order $(1+log x) slash x$ by #xr("kernel-tails"). Multiply #xr("jump") by these two sets of nonnegative coefficients and sum.
]

#ex([A nonnormal cubic])[
  For an $S_3$ closure and its three-letter action, the values on the identity, a transposition and a three-cycle are $(3,1,0)$ and $(0,2,3)$. Their class-size weighted means are $1$ and $2$. Subtracting inequalities would lose the direction of the second bound. Counting the moving letters before summation preserves it.
]

== Where the sums tend <sec-limit>

We shall need a limit, without a rate, for $F_K (x)$. It must be obtained independently of the critical-line assertion. We recall the analytic input.

#ext([Hecke],key:"hecke")[
  The Dedekind zeta function extends meromorphically to $CC$, with a single simple pole at $1$. Its completion
  $ abs(D_K)^(s slash 2) Gamma_RR (s)^(r_1) Gamma_CC (s)^(r_2) zeta_K (s) $
  is invariant under $s |->1-s$. Here $D_K$ is the discriminant, $(r_1,r_2)$ the signature, $Gamma_RR (s)=pi^(-s slash 2)Gamma(s slash 2)$ and $Gamma_CC (s)=2(2 pi)^(-s)Gamma(s)$. See #link("https://math.mit.edu/classes/18.785/2021fa/LectureNotes19.pdf#page=9")[Sutherland, Lecture 19, Remark 19.13] and #link("https://web.math.ucsb.edu/~agboola/teaching/2021/fall/225A/neukirch.pdf#page=486")[Neukirch, VII, §5].
]

For $t!=0$ the Euler product and $3+4 cos theta + cos(2theta)=2(1+cos theta)^2$ give
$ abs(zeta_K (sigma))^3 abs(zeta_K (sigma+i t))^4
  abs(zeta_K (sigma+2i t))>=1, quad sigma>1. $
Take logarithms and apply the trigonometric inequality to every prime power separately. If $1+i t$ were a zero, the product would tend to zero as $sigma$ decreases to one. This proves nonvanishing on that line away from the pole.

#lem([Removing prime powers],key:"remove-powers")[
  Put $P_K (z)=sum_p a_K (p)(log p)p^(-1-z)$ for $re z>0$. There is a holomorphic $R_K$ on $re z> -1 slash 2$ with
  $ P_K (z) = -frac(zeta'_K (1+z),zeta_K (1+z)) - R_K (z) $
  on the original half-plane. Thus $P_K$ has a meromorphic continuation to the larger half-plane.
]

#proof[
  A prime of residue degree $f$ over $p$ contributes $f(log p)sum_(j>=1)p^(-j f(1+z))$ to the negative logarithmic derivative. The terms with $j f=1$ form $P_K$. On $re(1+z)>=1 slash 2+eta$ the remaining terms over $p$ have total absolute value at most $C_eta n(log p) p^(-1-2eta)$ by the geometric series and $sum_(frak(p)|p) f_frak(p)<=n$. Sum locally uniformly for $eta>0$.
]

Writing $S=S_(a_K)$, define $U_K (z)=integral_0^1 S(x) x^(-z) dif x slash x$, holomorphic for $re z<1$ by #xr("kernel-tails"). For $0<re z<1$ absolute convergence and a change of variable give the identity
$ integral_1^oo F_K (x) x^(-z) (dif x)/x =
  calK(z) P_K (z) - 4/z^2 - U_K (z). $
At $z=0$ the principal parts of the first two factors of the product are $4 slash z$ and $1 slash z$. The explicit subtraction cancels the double pole. Let $b_K$ be the residue of the right side at zero, possibly zero. It is real by conjugation. Consequently the Laplace transform of
$ f_K (t)=F_K (e^t)-b_K, quad t>=0, $
extends holomorphically through every point of the imaginary axis. The function $f_K$ is Lipschitz by #xr("kernel-tails") and has at most linear growth.

#lem([A Tauberian argument],key:"lipschitz-tauberian")[
  If a Lipschitz function $f$ on $[0,infinity)$ has Laplace transform extending holomorphically through every point of the imaginary axis, then $f(t) arrow.r 0$ as $t arrow.r infinity$.
]

#proof[
  Extend $f$ by zero on the negative axis. Choose a Schwartz function $phi$ whose Fourier transform $hat(phi)$ is smooth, compactly supported and equal to one at zero. Use the convention $hat(phi)(xi)=integral_RR phi(u)e^(-i xi u) dif u$. For $delta>0$ write $phi_delta (u)=delta^(-1)phi(u slash delta)$ and let $M$ be the Laplace transform.

  Apply Fourier inversion to $phi_delta$ in its convolution with $f(t)e^(-sigma t)$, $sigma>0$. Now let $sigma$ decrease to zero. Linear growth and rapid decay give dominated convergence on the time side, and the continuation gives uniform convergence on the compact frequency interval. We obtain
  $ (f ast phi_delta)(t)=1/(2pi) integral_RR M(i xi)hat(phi)(delta xi)e^(i t xi) dif xi. $
  The right side tends to zero by the Riemann–Lebesgue lemma. Since $integral phi_delta=1$, the error from replacing $f(t)$ by the convolution is at most
  $ "Lip"(f) delta integral_RR abs(u phi(u)) dif u
    + abs(f(t)) integral_t^oo abs(phi_delta (v)) dif v. $
  Here the Lipschitz constant is taken on the original half-line. The last term accounts for crossing zero and tends to zero for fixed $delta$. Send $delta$ to zero.
]

#cor([The smoothed limit],key:"smoothed-limit")[
  For every $K$, $F_K (x) arrow.r b_K$. For the chosen $L$ and all sufficiently large $x$, there exists an unramified completely split prime in $[x^A,x^(A+1)]$.
]

#proof[
  The first assertion follows by applying #xr("lipschitz-tauberian") to $f_K$. For the second, suppose there are arbitrarily large $x$ with no such prime. Take $u=(A+1 slash 2)log x$. On $u<=t<=u+1$, the primes contributing to $S_(a_L)(e^t)$ lie outside the interval, since in a Galois extension an unramified degree-one prime implies complete splitting. The finitely many ramified primes lie below the interval for large $x$. Each tail contributes $bigO_L ((1+log x) slash sqrt(x))$ to the derivative by #xr("kernel-tails"). Hence the increment from $u$ to $u+1$ tends to zero. The first assertion makes it tend to $4$, a contradiction.
]
== Positivity and the possible real zero <sec-landau>

The finite estimate enters once more. The additive parameter is now $t=log x$. A jump from $x$ to $q x$ increases $t$ at least twofold. Put $E(t)=e^(-t slash 2)(1+t)^N$.

#lem([Telescoping],key:"telescope")[
  For some $C$ depending on $L$ and all $t>=0$,
  $ f_K (t)>=-C E(t), quad n f_QQ (t)-f_K (t)>=-C E(t). $
]

#proof[
  Start at large $t=t_0$. Use #xr("smoothed-limit") to choose $q_j$ at $x_j=e^(t_j)$ and put $t_(j+1)=t_j+log q_j$. For each of the two functions $g$ in the assertion, #xr("moved") gives
  $ g(t_(j+1))-g(t_j)<=C E(t_j). $
  Since $t_(j+1)>=2 t_j$, the ratio of successive errors is at most $2^N e^(-t_j slash 2)$ once $E$ is decreasing on this range. Make this at most $1 slash 2$. Summing and using $g(t_j)arrow.r 0$ gives $-g(t)<=2 C E(t)$. On the remaining compact interval increase the constant by continuity.
]

A lower bound alone is dangerous. A real zero of $zeta_K$ can give a singularity of the sign permitted by such a bound. The next step uses a positivity argument only for $QQ$.

#lem([Landau's argument],key:"landau")[
  Let $h>=0$ be locally integrable on $[0,infinity)$. Suppose $M(z)=integral_0^oo h(t)e^(-z t)dif t$ converges for $re z>0$ and continues holomorphically along the real interval $(-a,infinity)$ for some $a>0$. Then the integral converges absolutely on $re z> -a$.
]

#proof[
  If the abscissa of convergence $lambda$ is greater than $-a$, the continuation is holomorphic in some disc of radius $r>0$ around $lambda$. Take $b=lambda+r slash 4$. The Taylor series of $M(b-u)$ in $u$ converges at $u=r slash 2$. Its coefficients, obtained by differentiating at $b$ inside the original domain of integral convergence, are
  $ 1/(j!) integral_0^oo t^j h(t)e^(-b t) dif t >=0. $
  By monotone convergence, summing the series there gives a finite integral at $b-r slash 2<lambda$, which is impossible.
]

#thm([An integrated square-root estimate],key:"weighted-l1")[
  For each $0<delta<1 slash 2$ we have
  $ integral_1^oo abs(F_K (x)-b_K) x^delta (dif x)/x < infinity. $
]

#proof[
  First take $K=QQ$. On the real interval $0<s<1$, the alternating Dirichlet series
  $ (1-2^(1-s)) zeta(s) = sum_(j>=1)(-1)^(j-1) j^(-s) $
  is positive by pairing consecutive terms. The identity follows by continuation from $re s>1$, since the paired series converges locally normally on $re s>0$. Thus $zeta$ has no real zero in this interval.

  By the Mellin identity in #xr("sec-limit"), the Laplace transform of $f_QQ$ continues holomorphically along $(-1 slash 2,infinity)$. The pole at zero was removed by subtracting $b_QQ$. The transform of $E$ is a finite linear combination of $(z+1 slash 2)^(-j-1)$ for $0<=j<=N$. By #xr("telescope"), $h=f_QQ+C E>=0$. Apply #xr("landau") to $h$, and use $abs(f_QQ)<=h+C E$ to conclude.

  For $K$ general the two inequalities in #xr("telescope") imply
  $ -C E(t)<= f_K (t) <= n f_QQ (t) + C E(t). $
  Thus $abs(f_K)<=n abs(f_QQ)+C E$. Multiply by $e^(delta t)$, integrate, and substitute $x=e^t$.
]

#proof(what:[Proof of #xr("erh")])[
  The integral $integral_0^oo f_K (t)e^(-z t) dif t$ is holomorphic throughout $re z> -1 slash 2$ by #xr("weighted-l1"). On $0<re z<1$ it equals
  $ calK(z) (-frac(zeta'_K (1+z),zeta_K (1+z))-R_K (z)) -
    4/z^2 - U_K (z) - b_K/z. $
  By uniqueness, this meromorphic expression has only removable singularities in $-1 slash 2<re z<1$. A zero of $zeta_K$ with $1 slash 2<re s<1$ would give a pole of its logarithmic derivative at $z=s-1$. By #xr("kernel-transform"), $calK$ is finite and nonzero there. All other terms are regular by #xr("remove-powers") and the definition of $U_K$. This is impossible.

  The Euler product and the argument in #xr("sec-limit") handle $re s>=1$. The gamma factors have no zeros or poles in the open critical strip, so #xr("hecke") excludes zeros with $0<re s<1 slash 2$. Finally $Z_K (s)=(s-1) zeta_K (s)$ extends to a nonzero value at $1$. This proves the assertion.
]

#source[Compare the quantifiers in #raw("Statements/ExtendedRiemannHypothesis.lean"). Entireness is asserted for the pole-removed function, with its values specified by the Dirichlet series on $re s>1$. The assertion concerns all number fields and zeros with strictly positive real part. The argument above is a mathematical deduction from the imported finite estimate. It has not been checked in Lean.]

#problems[

#exercise([The constant term])[
  Write $zeta_K (s)=r_K (s-1)^(-1)+c_K+bigO(s-1)$. Express $b_K$ in terms of $c_K slash r_K$ and $R_K (0)$. In particular, find the constant coefficient of the Laurent expansion of $calK$ at zero.
]

#exercise([Other kernels])[
  Replace the fourth power in $H$ by an integer $r>=2$ and the constant $4$ by $r$. Determine the Mellin transform. Which part of the arithmetic estimate would have to be proved anew to apply this argument?
]

#exercise([Disjoint unions])[
  Let $E$ be a finite $G$-set with $a$ orbits. Show that its fixed-point weights have mean $a$. Formulate and prove the versions of #xr("moved") and #xr("weighted-l1") for the finite étale algebra corresponding to $E$.
]

#exercise([Scale of the error])[
  In the finite estimate replace $m^(-1)$ by $m^(-alpha)$, where $0<alpha<=1$. Locate the strip in which all the nontrivial zeros must lie. Explain why the prime powers put a limit on this particular proof even if the arithmetic error were smaller.
]

#exercise([Signs])[
  The inequalities of #xr("telescope") are compatible with a function as large as $e^(-t slash 3)$ if only the first bound is retained. Compare this example with the sign of the residue of $-zeta'_K slash zeta_K$ at a real zero and the sign of $calK$ on $(-1 slash 2,0)$.
]
]
