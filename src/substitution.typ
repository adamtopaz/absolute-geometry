#import "style.typ": *
#let height2=math.op("h₂")

= One multiplier from many primes <ch-substitution>

#intro[The modular order was designed so that an integral error survives an integer matrix. We now use this simple observation twice. First we combine separate congruences at different primes into an approximation of any scalar multiple. Then we substitute these approximations into a comparison of tensors. The cost of a crossing bounds how much can be saved.]

== Three rates of growth <sec-multiplier>

Fix a modular plane $Phi$. Write $N(X)=sum_i log abs(A_i)$ for the logarithmic size of a tensor's full ambient box. Write
$ h(X)=log max(1,norm(X)_infinity), quad
  height2(X)=log(1+h(X)). $
The second logarithm is useful because the loss in #xr("power-cross") depends only logarithmically on the exponent bounding the entries.

#defn([Approximating every multiplier],key:"multipliers")[
  A positioned nonzero integral tensor $T$ admits rates $(s,a,c)$, with $s,a>=0$ and $c>0$, if along a sequence of integers $n$ tending to infinity, for every real $theta$ there is a rational $D$ on the alphabets of $T^n$ with
  $ theta T^n approx_(exp(-c n+o(n))) D, quad
    Phi(D)<=s n+o(n), quad height2(D)<=a n+o(n). $
  All three remainders are uniform in $theta$, which may vary with $n$. The positions of the legs are fixed throughout.
]

The case $a=0$ permits entries bounded by $exp(H n)$ for any fixed $H$. It also permits much larger entries, for example $exp(exp(sqrt(n)))$. The rate $c$ is an accuracy, whereas $s$ bounds the cost paid to reach it.

#lem([Combining prime powers],key:"prime-approx")[
  Take a sequence of powers $n$ tending to infinity. At each $n$ take a finite collection of pairwise coprime integers $m_i>=2$ and integral arrays $Y_i$ such that
  $ T^n equiv Y_i mod m_i, quad
    norm(T^n)_infinity exp(c n)<=product_i m_i. $
  Suppose, uniformly over this collection,
  $ Phi(Y_i)<=s n+o(n), quad height2(Y_i)<=a n+o(n), $
  and the number of moduli is at most $exp(lambda n+o(n))$. Then $T$ admits rates
  $ (s+lambda g(I),a,c), $
  where $I$ is the set of positions of its legs and $s,a,lambda>=0$. When the positions are in the unit disk one has $g(I)<=pi$.
]

#proof[
  Put $M=product_i m_i$ and $k=floor(theta M)$. Choose $0<=k_i<m_i$ with
  $ k_i (M slash m_i) equiv k mod m_i. $
  The difference $k slash M-sum_i k_i slash m_i$ is integral by the Chinese remainder theorem. Consequently
  $ D=sum_i frac(k_i,m_i)Y_i $
  agrees with $(k slash M)T^n$ modulo one. Replacing $k slash M$ by $theta$ introduces error at most $norm(T^n)_infinity slash M$. The sum bound of #xr("spectral-subset") gives the stated cost. If there are $r$ moduli then $h(D)<=log r+max_i h(Y_i)$, so its second logarithm is at most $a n+o(n)$. Here $r>=1$ for positive $n$ since the target is nonzero integral. The last assertion follows by bounding the support function by one in #xr("half-perimeter").
]

#ex([Two moduli])[
  Take $m_1=8,m_2=9$ and $k=5$. We may use $k_1=5,k_2=4$, since $5 dot 9+4 dot 8=77 equiv 5 mod 72$. Thus $(5 slash 8) Y_1+(4 slash 9) Y_2$ represents $5 T^n slash 72$ modulo the integers. The two cost bounds combine by a maximum with a fixed label cost. The two precisions combine by multiplication.
]

#lem([Changes of presentation],key:"rate-rules")[
  In #xr("multipliers") the following operations are valid.
  + Restrict to a box containing the support, or group legs at the same site, without changing the rates.
  + Move the legs by distances at most $epsilon$. The resulting rates are $(s+epsilon N(T),a,c)$.
  + For each fixed positive integer $p$, the tensor $T^p$ admits rates $(p s,p a,p c)$.
]

#proof[
  Select the same subbox in every factor of the approximant and of the integer correction. Grouping at a site just reindexes these arrays. The movement estimate is #xr("wire-move") on the power alphabets. For the last rule, put $l=ceil(n slash p)$ and $r=p l-n$. Tensor all arrays with $T^r$ and permute factors. This preserves integral corrections and multiplies the error by at most $max(1,norm(T)_infinity)^r$. The change in $h$ is bounded for fixed $p,T$ and the additional cost is at most $r Phi(T)$. Use $0<=r<p$ and $n=p l+O(1)$.
]

== A lower bound from the marked square <sec-marked-transfer>

On a finite set $Lambda$ including the four marked points of #xr("sec-marker-setup"), let $P_w^*$ be the product of the two $w$-letter wires on the marked diagonals, with singletons elsewhere. Its value is $32 log w$.

#prop([Substitution into a comparison],key:"marked-transfer")[
  Take nonzero integral tensors $X,U$ on these sites and $w>=2$. Suppose
  $ P_w^* ≼_M X U, quad
    max(N(X),N(U),h(U),log w)<=B. $
  If $X$ admits rates $(s,a,c)$ with $c>=10B$, then
  $ 32 log w<=s+Phi(U)+16 sqrt(2) a. $
]

#proof[
  Fix $0<eta<(log 2) slash 2$. Along the powers of #xr("multipliers") use #xr("mod-test") with multiplier $1 slash 2$, copy rate $eta$ and accuracy rate $7B+1$. In each of the at most $exp(eta n)$ terms, substitute the approximant $D_j$ for $2^(-h_j)X^n$. This is possible because the same good powers work for every multiplier. Use $D_j U^n$ inside the given sign restriction. All inserted integer corrections remain integral.

  An output entry involves at most $exp(2 B n)$ input entries, each multiplied by an entry of $U^n$ of size at most $exp(B n)$. Thus the resulting sum $Z$ approximates $(P_w^*)^n slash 2$ modulo one with error at most
  $ exp(-(7B+1)n)+exp((eta+3B-c)n+o(n)). $
  This is at most $w^(-6n)$ for all large good $n$, since $B>=log w>=log 2$. Also
  $ h(Z)<= (eta+3B)n+max_j h(D_j), $
  giving $height2(Z)<=a n+o(n)$. The approximation to a half-integer entry excludes the empty sum for large $n$. By the value laws
  $ Phi(Z)<=n(s+Phi(U)+eta g(Lambda))+o(n). $

  Delete singleton legs. We now have the hypothesis of #xr("power-cross") with alphabet size $q=w^n$ and $K=h(Z) slash (n log w)$, which may depend on $n$. The four marked sites are the image of $u$ under $x mapsto 8x+(0,-3)$. Pulling the plane back under this map and dividing values by eight again gives a modular plane. Hence
  $ Phi(Z)>=32 n log w-16 sqrt(2)(1+log(4(K+8))). $
  The parenthesis is at most $height2(Z)+O(1)$ for large $n$. Combine the bounds, divide by $n$ and take the limit along the good powers. Finally let $eta$ tend to zero.
]

Notice which entry heights this proposition constrains. The auxiliary tensor $U$ must be controlled before choosing the approximation rate. There is no entry height of $X$ in $B$. Even the number of letters of a single leg enters only through the logarithmic box size.

#source[Compare project 11, #raw("P/M59938.lean"), the multiplier condition and the substitution at the four marked points. See Rodgers, #link("https://doi.org/10.5281/zenodo.25220760")[_An arithmetic system of measured subspaces_], §4.4, for the fixed exponential height version. The second logarithm and the charge for a growing collection of moduli come from #xr("power-cross") and #xr("prime-approx").]

#problems[
#exercise([Changing the moduli])[
  Suppose the $m_i$ are powers of distinct primes and the logarithm of their product is polynomially bounded in $n$. Show that $lambda=0$ suffices in #xr("prime-approx"). How does the assertion change if unit moduli are included?
]
#exercise([The integral correction])[
  In #xr("marked-transfer") replace the sign maps by integer matrices whose entries are bounded by $exp(B' n)$. Derive a sufficient condition on $c$ in terms of the number of sites and $B'$. Identify the step which would fail for unrestricted rational matrices.
]
]
