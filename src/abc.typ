#import "style.typ": *

= The rational abc inequality <ch-abc>

#intro[We return to the three collision divisors of a binary law. Excess multiplicity over the reduced divisor gives the three contacts needed in the construction of a section. We shall show how an excess that is too large would make the two rounds of equations apply. This chapter uses one global arithmetic input, #xr("global-vanishing"). All the other steps of the deduction have proofs in the text.]

== The inequality in geometric form <sec-abc-geometric>

Let $x=a slash c$, $1-x=b slash c$, where $a,b$ are positive coprime integers and $a+b=c$. Put
$ H=log c, quad R=log rad(a b c). $
By #xr("binary-height"), $H$ is the degree of the positive part of the entropy divisor, and $R$ is the degree of its reduced support. The total excess of the three collisions is
$ log a+log b+H-R. $
For example, every prime power $p^d$ exactly dividing one of $a,b,c$ contributes $(d-1)log p$ to the excess.

#thm([A bound for the reduced support],key:"abc-log")[
  Assume #xr("global-vanishing"). For every integer $j>=2$ there is a computable threshold $B_j$ such that
  $ H>=B_j quad ==> quad R>(1-1 slash j) H. $
  We will use $B_j$ of #xr("sec-abc-size"). In particular, for each real $eps>0$ there is a constant $K_eps$ with
  $ c<=K_eps rad(a b c)^(1+eps). $
]

Before proving the bound, compare the degrees with the geometric proof. Over a curve the Wronskian has degree $2H$ plus a canonical term, and its zeros contain the excess of the three collisions. Here the degree cost will be $N$ for a gain of $D$ copies of that excess. At the two divisors with values $a,b$ there are additional degree bounds on the separate coordinates. They replace the cost $N H$ by the smaller quantity
$ D(log a+log b)+(N-2D)H. $
Subtracting this from $D$ times the total excess leaves
$ D(H-R)-(N-2D)H. $
Thus even when $a$ is very small, a conjectural counterexample would provide a margin proportional to $H$. We must show that the losses in representing the excess and in taking the derivatives are smaller than this margin.

== Representing multiplicities by a bounded list <sec-factor-list>

#lem([Compression of prime powers],key:"compress-powers")[
  For each positive integer $x$ and integer $r>=1$ there is a factorization
  $ x=w product_(e=1)^r u_e^e $
  in positive integers, with the $u_e$ pairwise coprime, such that
  $ sum_(e=1)^r (e-1)log u_e >=
    (1-2 slash r)log x-log rad(x). $
]

#proof[
  For $p^d$ exactly dividing $x$ with $d>=1$ take
  $ q=ceil(d slash r), quad e=floor(d slash q). $
  Then $1<=e<=r$. Put $p^q$ in $u_e$ and the remainder $p^(d-q e)$ in $w$. Every prime is assigned to just one index. Since $d-q e<=q-1$,
  $ q(e-1)>=d-2q+1>=(1-2 slash r)d-1. $
  Multiply by $log p$ and sum. When $x=1$ the empty products give the assertion.
]

#ex([A residual factor])[
  Take $r=5$ and $x=2^13 3^4 5^8$. The choices $(q,e)$ are $(3,4),(1,4),(2,4)$ respectively. Thus $u_4=2^3 dot 3 dot 5^2$, $w=2$, and the other $u_e$ equal one. The residual factor may share primes with one of the $u_e$. It will occur only in the equation and is excluded from the list on which we require coprimality.
]

== The two margins <sec-abc-margins>

After interchanging $a,b$ assume $a<=b$. Take $c>=4$. Suppose for a contradiction that
$ R<=(1-1 slash j)H. $
Take the parameters of #xr("sec-collision-equations"). We will require
$ frac(D,j)-frac(6D,r)-12 n^2-(N-2 D)>=1. $
Apply #xr("compress-powers") to $x_0=a,x_1=b,x_2=c$, obtaining $w_v,u_(v e)$. These choices and $(A,B)=(a,b)$ define a positive integral point $z$ satisfying the three equations $rho_v=0$. Put
$ J=4H, quad tau_l=frac(log z_l,J). $
All coordinates are between $1$ and $c$, so $0<=tau_l<=1 slash 4$.

#prop([The first height inequality],key:"margin-first")[
  The chosen divisors of round zero have pairwise coprime values and
  $ gamma_0+1 slash k <= sum_(v,e) G_e frac(log u_(v e),J). $
]

#proof[
  Pairwise coprimality follows from the construction and pairwise coprimality of $a,b,c$. Put $S=log a+log b+H<=3H$. The total of $e log u_(v e)$ is at most $S$. Since $G_e>=(e-1)D-4n^2 e$, the lemma gives
  $ sum_(v,e) G_e log u_(v e) >= D(S-R)-(2 D slash r+4n^2) S. $
  The growth allowance of round zero is exactly
  $ J gamma_0=D(log a+log b)+(N-2D)H. $
  Subtract. The difference is at least
  $ D(H-R)-(6D slash r+12n^2+N-2D)H >= H $
  by the contradictory hypothesis and the parameter inequality. As $k>=4$, this is at least $J slash k$.
]

#prop([The second height inequality],key:"margin-second")[
  In round one, $b,c$ are coprime and
  $ gamma_1+1 slash k <= (3 kappa+2) frac(log b+log c,J). $
]

#proof[
  We have $b>=c slash 2>=sqrt(c)$. The right side is at least $3(3 kappa+2) slash 8$. Subtracting $gamma_1=(2 kappa+1) slash 2$ leaves $(kappa+2) slash 8>=1 slash k$.
]

The second calculation explains the freedom to let $kappa$ be very large. The same factor occurs on both sides of this last comparison. In the first comparison the price of elimination is measured only by the number of derivatives.

#source[The factorization and the two inequalities correspond to #raw("M63695.w533247") and #raw("M53227.w970533") in project 11. The size comparison for the first inequality is #raw("M41697.w551207").]

== Choosing the depth <sec-abc-size>

For $j>=2$ use the following integers, keeping $n$ for the length of a vector.
$ h=4j-floor(j slash 11)-2, quad m=2^h, quad n=m+1, $
$ r=600j, quad t=40 n^2, quad i=5t, $
$ D=10t(2h+5), quad N=2D+77t, $
$ kappa=(2n+2)N(2m)! (N+1)^(2m), $
$ k=(r+2)^3 (N+1)+4 kappa+2. $
The threshold for the logarithmic height will be
$ B_j=cal(B)(3r+5,2,n,k)+2 $
with the explicit function of #xr("sec-explicit-scale").

#lem([Verification of the numerical margin],key:"abc-margin-numeric")[
  These parameters allow the construction of #xr("abc-certificate") and satisfy the comparison of #xr("sec-abc-margins").
]

#proof[
  We have $h>=6$, so $t>=1000$. Thus #xr("abc-parameters") gives the required nonzero section. The elimination and multiplier cutoffs are exactly the ones of #xr("sec-collision-equations"). As $r=600j$, we have
  $ frac(D,j)-frac(6D,r)=frac(99D,100j). $
  Now $D slash t=20h+50>= (860 slash 11)j+10$. Consequently
  $ frac(99D,100j t) >= 77.4+frac(9.9,j), quad
    frac(12n^2+N-2D,t)=77.3. $
  The remaining margin exceeds $0.1t>=1$.
]

#proof(what:[Proof of #xr("abc-log")])[
  Suppose $H>=B_j$ and the asserted lower bound for $R$ fails. In particular $c>=4$. Use the point $z$ and weights from #xr("sec-abc-margins"). There are $3r+5$ variables, three equations and at most $3r+2$ divisor slots, counting any padding. Their numbers, $n$ and the number of rounds are at most $k$. Each equation or divisor polynomial has ordinary degree at most $1+r^2<=k$ and coefficients of absolute value at most one. The exponents are bounded by $k$, since $G_e<=r D$ and $3 kappa+2<=k$.

  We have $J>=cal(B)(3r+5,2,n,k)$. All coordinate and divisor values are positive and at most $c$, and #xr("margin-first") and #xr("margin-second") give the required height margins. Thus every hypothesis of #xr("global-vanishing") is met. Choose $M=b c$, whose logarithm is at most $2H<=k J$. By #xr("certificate-evaluation") this is impossible.

  Finally choose $j$ with $1 slash (j-1)<=eps$. Above the threshold we have $H<(1+eps)R$, and below it we may take $K_eps=exp(B_j)$. This proves the inequality.
]

#cor([Asymptotic comparison of the divisors],key:"entropy-abc")[
  Under the same input, for the binary entropy divisor $D(x)$ one has
  $ liminf_(h(x) arrow.r infinity)
    frac(cdeg D(x)_"red",cdeg D(x)^+) >= 1 $
  as $x$ ranges over rational numbers in $(0,1)$.
]

#proof[
  Apply #xr("abc-reform") to the inequality just proved.
]

#memo([What the comparison uses])[
  The entropy divisor identifies the height and radical. The Witt carry gives the additive law for varying the digits. The filtered count supplies sections whose degree per unit of contact tends to two. The derivative and projection arguments make the sections usable at a point. The global vanishing theorem is where the places of the integers have to be compared. Dropping that input leaves a local construction and a conditional implication.
]

#source[The two-round contradiction is the implication #raw("M41697.w466079"). The parameter functions are #raw("M09223.w100910") through #raw("w710886"). The arithmetic source assembles the global input and the argument for the rational bound in #raw("M51623.w873140.v942309").]

#problems[
#exercise([Dependence on the depth])[
  For $r=600j$ and $t=40n^2$, find the least integer $h$ that makes the numerical margin hold for a given $j$. Explain the role of the subtraction $floor(j slash 11)$ when bounding the threshold.
]

#exercise([Small and large heights])[
  Apply the first margin with $a=1$. Explain why replacing $J gamma_0$ by $N H$ would lose precisely the advantage needed in this case.
]

#exercise([A sequence at the boundary])[
  Let $a=1$, $b=2^d-1$, $c=2^d$. Deduce that the logarithm of the radical of $2^d-1$ is asymptotic to $d log 2$ under the same global input. Extend this to $u^d-v^d$ for fixed coprime $u>v>0$.
]
]
