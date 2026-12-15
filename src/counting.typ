#import "style.typ": *

= The cost of three marked points <ch-counting>

#intro[On a curve the Wronskian has degree two in the sections and gains one copy of the ramification divisor. How small can the ratio of degree to gain be on the arithmetic jet space? There are two answers. At fixed prime and depth one pays a strictly positive excess. On going up the tower one can obtain a ratio as close to two as desired, uniformly in the prime.]

== Why the exact degree is impossible <sec-finite-gap>

Use the three frames $A,B,C=A+B$ of #xr("sec-ramified-contact"). Suppose a nonzero section $Q$ of integer weight $N P$ has
$ v_(g,e) (Q)>=(e-1) D $
for the three frames and all positive $e$ prime to $p$. Here $D>0$. Set $d=D P$. The partial weight at every marked point must be at least $d$. Indeed, a nonzero piece of $X$-weight $c$ stays nonzero after $X=[x]U^e$ and has $x$-exponent $c$. This uses invertibility of the power map on strict units. By #xr("contact-frame") one has $e c >=(e-1)d$. Let $e$ tend to infinity.

The first two marked points force $N>=2D$. At equality $Q$ would have weight $d$ in each of $A,B$ separately. For $t$ invertible one would then have
$ Q(A+(1-[t])B,B)=t^d Q([t^(-1)](A+B)-B,B). $
The third marked point implies the right side is polynomial in $t^(-1)$. The left side is polynomial in $t$, so the common value is constant. At $t=1$ it is $Q(A,B)$. We have found a family of shears fixing the section. To see how large the family is, we need an elementary property of the Witt group.

#lem([Adding multiplicative representatives],key:"teich-dominant")[
  Put $r=m+1$. The morphism of affine spaces over $k$
  $ (t_1,dots,t_r) |-> sum_(i=1)^r [t_i] in W_r $
  is dominant and generically étale.
]

#proof[
  Write $S_l$ for digit $l$ of the sum, initially over the integers. Differentiate the $l$th ghost identity with respect to $t_i$, then divide by $p^l$ *before* reducing modulo $p$. The resulting integral identity is
  $ sum_(j=0)^l S_j^(p^(l-j)-1) frac(partial S_j,partial t_i)
    =t_i^(p^l-1). $
  Thus a lower triangular matrix with diagonal one takes the Jacobian to $(t_i^(p^l-1))_(l,i)$. Its determinant has distinct monomials with coefficients $plus.minus 1$. The Jacobian criterion gives the assertion.
]

Consequently the sums of $r$ elements $1-[t_i]$ are also dense. An identity of polynomials invariant under the corresponding shears extends to every shear $(A,B) |-> (A+Z B,B)$. Where $B$ is a unit one can take $Z=-A slash B$, giving $Q(A,B)=Q(0,B)=0$. This contradicts nonvanishing. The next argument gives a quantitative form.

#thm([A strict degree bound at finite depth],key:"finite-depth-gap")[
  If a nonzero $Q$ has partial weight at least $D P$ in each of the three marked frames, then
  $ frac(N,D)>=2+frac(1,(m+1)P+m). $
  This applies in particular to the contact conditions above.
]

#proof[
  Put $s=(N-2D)P>=0$ and consider the polynomial
  $ G(t,B)=Q(- (sum_(i=1)^r [t_i]) B,B). $
  It is nonzero by #xr("teich-dominant") and invertibility of multiplication by $B$ on a dense open. Every monomial in $t$ has total degree between $d$ and $d+s$. Indeed, digit $l$ of the first argument has degree $p^l$ in $t$, and the first and second partial weight bounds give these two limits.

  Fix an index $j$. In $G$ substitute $t_j=1+u$. Assign $u$ weight $P$, the remaining $t_i$ weight one, and the digits of $B$ weight zero. Now
  $ C=(1-[1+u]-sum_(i!=j)[t_i])B. $
  The digits of $1-[1+u]$ vanish at $u=0$, so digit $l$ has minimum weight at least $P>=p^l$. In the other summands the corresponding bound is $p^l$. Witt addition and multiplication by $B$ preserve these lower bounds. The third marked frame now shows that all monomials of the expansion have weight at least $d$.

  Take a nonzero coefficient polynomial in $t_j$ after fixing the exponents of all the remaining $t_i$. Write $a$ for their sum. If $a<d$, that polynomial has degree at most $d+s-a$ and is divisible by
  $ t_j^(d-a) (t_j-1)^ceil((d-a) slash P). $
  The two factors are coprime, so $a>=d-P s$. The same inequality holds when $a>=d$.

  For a monomial of total degree $L$ sum these inequalities over $j$. Each exponent occurs $r-1$ times. We obtain
  $ r(d-P s)<=(r-1)L <= (r-1)(d+s), $
  or $d <= (r P+r-1)s$. This gives the claimed bound.
]

At length one this argument gives the familiar degree three of a polynomial divisible by $A B(A+B)$. At higher length it explains why one should look for a sequence of linear systems. It rules out an exact scalar substitute for the Wronskian within this class of weighted sections. The bundle map of #xr("ch-kodaira") lives in a different space.

== Entropy on the monomials <sec-gibbs-digits>

We now construct sections. Allow any list of $q>=2$ frames, an extra partial weight $i>=1$, and a real parameter $T>0$. Continue to use $h$ and $w$ from #xr("sec-second-weight"). Write
$ H_m=sum_(j=1)^m 1/j, quad
  Z=sum_(alpha in NN^m) exp(-h(alpha) slash (T P)). $
Here the indices in $alpha$ run from $1$ to $m$. The series factors as a finite product of convergent geometric series. Give $alpha$ probability
$ pi(alpha)=Z^(-1) exp(-h(alpha) slash (T P)). $

#prop([The law of an exponent vector],key:"gibbs-digits")[
  This probability law uniquely maximizes
  $ Ent(nu)-frac(1,T P) bb(E)_nu h $
  among probability laws of finite mean $h$. The maximum is $log Z$. The entries $alpha_j$ are independent geometric variables on $NN$ with successive probability ratio $exp(-j p^j slash (T P))$.
]

#proof[
  The product expansion gives the last assertion and finite mean. Since $-log pi(alpha)=log Z+h(alpha) slash (T P)$, the difference from the claimed maximum is the relative entropy
  $ sum_alpha nu(alpha) log frac(nu(alpha),pi(alpha)). $
  It is nonnegative and vanishes exactly at $pi$. On this countable alphabet one may sum the nonnegative terms $a log(a slash b)-a+b$ for $a=nu(alpha)$ and $b=pi(alpha)$. The cross entropy is finite by hypothesis, so the same calculation bounds $Ent(nu)$ and justifies the identity.
]

#lem([Mean and tail],key:"gibbs-estimates")[
  For $X=w(alpha) slash P$ under this law and $z>=0$,
  $ T H_m-2 <= mu:=bb(E)X <= T H_m, $
  $
    Prm(X>z)<=1-(1-exp(-z slash T))^m <=m exp(-z slash T). $
]

#proof[
  Let $E_j$ be independent exponentials of rates $j slash T$. Put $delta_j=p^j slash P$. Then $floor(E_j slash delta_j)$ has exactly the law of $alpha_j$. On this probability space,
  $ 0<=sum_(j=1)^m E_j-X<sum_(j=1)^m delta_j < 2. $
  Taking expectations proves the mean estimates.

  The sum of the $E_j$ has the same law as the maximum of $m$ independent exponentials of rate $1 slash T$. Indeed, the first of these $m$ clocks rings at rate $m slash T$. By the memoryless property the remaining waiting times are independent exponentials of their original rate. Iterating gives the independent spacings with rates $m slash T,(m-1) slash T,dots,1 slash T$. The distribution function of the maximum and the union bound now give the two tail estimates.
]

The factor $j$ in $h$ has acquired a probabilistic meaning. It gives a mean proportional to the harmonic sum $H_m$ for the ordinary weight, while the upper tail is controlled by an exponential with scale $T$. We will use the gain in the mean to pay for the extra marked points.
== Counting linear conditions <sec-count-conditions>

For a family of monomials define its mass to be the sum of $exp(-h slash (T P))$ over the family, with multiplicities. Use the same definition for coefficient equations, using the weight of the output monomial whose coefficient is to vanish.

#lem([Filtered linear algebra],key:"filtered-count")[
  Suppose there are finitely many unknowns, each of nonnegative integer weight, and linear homogeneous equations of nonnegative integer weights. An equation of weight $b$ may involve only unknowns of weight at least $b$. If the mass of the unknowns exceeds that of the equations, there is a nonzero solution.
]

#proof[
  Put $z=exp(-1 slash (T P))$. The mass of any family is
  $ (1-z) sum_(l>=0) z^l  thin dot thin
    card braces("members of weight at most" l). $
  This follows by summing the geometric series for each member. Thus for some $l$ there are more unknowns than equations of weight at most $l$. Set all heavier unknowns to zero. The heavier equations hold automatically and the remaining finite system has a nonzero kernel.
]

#thm([Existence of sections],key:"section-count")[
  For $q>=2$, $m,i>=1$ and $T>0$ set
  $ R=m exp(-D slash T) (-T log(1-exp(-i slash T))+T slash i). $
  If the integers $D,N>=0$ satisfy
  $ q(D+i)+q R <= N+(q-2)(T H_m-2), $
  then $cal(V)_m (N,D,i)$ is nonzero for every prime $p$ and every list of $q$ frames.
]

#proof[
  Write $x_+=max(0,x)$. In each count divide the mass by $Z^2$, the total mass of two unrestricted positive-digit multi-indices $alpha,beta$. Thus normalized sums become expectations for independent copies $X,Y$ of the variable of #xr("gibbs-estimates").

  *Unknowns.* For fixed $alpha,beta$, the powers of $A_0,B_0$ must add up to $N P-w(alpha)-w(beta)$. There are
  $ (N P+1-P X-P Y)_+ $
  possibilities. The normalized mass of unknowns is therefore at least $N P+1-2P mu$.

  *Equations of small partial weight.* For one frame, first kill every monomial of $Q_g$ with $X$-block weight less than $(D+i)P$. Here and in the count below the random variable $X$ records only the positive digits of the first block. For fixed positive-digit indices, there are at most $((D+i)P-P X)_+$ choices of the exponent of the first digit of that block. The other first-digit exponent is determined, and we can ignore its nonnegativity when bounding the count from above. Thus this part costs at most
  $ P(D+i-mu)+bb(E)(P X-(D+i)P)_+. $

  *Equations of excessive pole order.* In #xr("contact-frame"), coefficients with $c<(D+i)P$ are already zero. For $c=(D+i)P+s$ with $s>=0$, the condition fails exactly when
  $ w(alpha)>D P+e(i P+s). $
  For $e=1$ no equation is needed. For each $e>=2$ prime to $p$ kill the indicated coefficients of $Q_g ([x] U^e,T')$, where $T'$ denotes the second vector. Again the exponent of its first digit is determined. An upper bound on the normalized mass is obtained by including *every* $e>=2$ and dropping all remaining restrictions on $s,alpha,beta$. The resulting bound is
  $ sum_(e>=2) sum_(s>=0) Prm(P X>D P+e(i P+s)). $

  The last expectation in the small-weight count is exactly the missing $e=1$ sum, by integrality of $P X$. By #xr("gibbs-estimates") the combined double sum is at most
  $ m exp(-D slash T) sum_(e>=1)
       frac(exp(-e i slash T),1-exp(-e slash (T P))). $
  Use $(1-exp(-a))^(-1)<=1+1 slash a$ for $a>0$. The geometric and logarithmic series bound the last expression by
  $ m exp(-D slash T) (frac(1,exp(i slash T)-1)
       -T P log(1-exp(-i slash T)))<=P R. $
  Thus the normalized cost per frame is at most $P(D+i-mu+R)$.

  *Conclusion.* All linear maps used to write these equations respect the filtration of #xr("digit-filtration"). In particular a coefficient of weight $b$ receives contributions only from unknowns of weight at least $b$. The normalized mass of the unknowns exceeds the total cost by at least
  $ 1+P(N+(q-2)mu-q(D+i)-q R)>=1, $
  using the lower mean bound. Apply #xr("filtered-count"). The surviving section satisfies both requirements of #xr("sections-contact").
]

#source[The probability law rewrites the series #raw("M82031.v333875") of project 11. The source conditions on the mean, tail and pole sum are #raw("w930770"), #raw("w888298") and #raw("w478426") there. The numerical hypothesis is #raw("w111917"). Our proof uses a coupling with exponential spacings to obtain the first two estimates. The passage to sections corresponds to #raw("M53904.w811957") and #raw("M53904.w441839").]

== Approaching the Wronskian degree <sec-near-two>

#cor([Explicit parameters],key:"abc-parameters")[
  Let $a>=0$ and $t>=1000$ be integers. Set
  $ m=2^a, quad D=10t(2a+5), quad i=5t, quad N=2D+77t. $
  At any prime and in any three frames there exists a nonzero section in $cal(V)_m (N,D,i)$.
]

#proof[
  Take $T=20t slash L$, where $L=log 2$. We give the estimates because the linear term $77t$ will enter the final height calculation. One has
  $ H_m >= log m+0.5693. $
  Indeed $H_l-log l$ decreases and $H_l-log(l+1)$ increases to the same limit, by integral comparison. Use $H_63>4.7282$ by rational addition, and $0.693147<L<0.693148$ by summing $2 sum_(j>=0) 3^(-2j-1) slash (2j+1)$ through $j=6$ and bounding the tail geometrically.

  Here $m exp(-D slash T)=2^(-5 slash 2)<0.177$, and $exp(-i slash T)=2^(-1 slash 4)<0.841$ by taking fourth powers. Since $0.159^3>1 slash 256$, we have
  $ -log(1-exp(-i slash T))<8L slash 3. $
  It follows that
  $ frac(3 R,t) < 3 dot 0.177 (frac(160,3)+frac(4,1000 L))<28.33. $
  On the other hand, the available allowance is
  $ frac(N+T H_m-2-3(D+i),t)
     >=12+frac(20 dot 0.5693,L)-frac(2,t)>28.42. $
  The numerical hypothesis of #xr("section-count") follows.
]

#thm([The limiting degree],key:"limit-degree")[
  For the three marked points and any fixed prime, consider the infimum of $N slash D$ over $D>0$ and all nonzero sections of weight $N P$ with contact at least $(e-1)D$ for every tame $e$. At each finite depth this infimum is strictly greater than two. As the depth tends to infinity it tends to two, uniformly in the prime.
]

#proof[
  The lower bound is #xr("finite-depth-gap"). For $m=2^a$ the upper bound is
  $ 2+frac(77,10(2a+5)) $
  by #xr("abc-parameters"). To increase $m$ by one, pull back by truncation and raise the polynomial to its $p$th power. This multiplies all integer weights and contact orders by $p$, preserving normalized degrees and contacts. Thus the infima decrease with $m$, and the uniform estimate follows for every depth.
]

This limit is the local numerical substitute for the geometric degree two in #xr("wronskian-abc"). It gives a section before an integer point is chosen. A nonzero polynomial on a jet space can still vanish at a specified point. The next task is to turn nonvanishing as a polynomial into a useful statement about its values.

#source[The parameters follow #raw("M09223.w336799") and the numerical estimates in #raw("M12122.w950292"). The lower bound and the limiting formulation here compare the linear systems themselves. They do not assume a global Diophantine estimate.]

#problems[
#exercise([Entropy and truncation])[
  Obtain the lower bound for the mean directly by summing $delta_j slash (exp(j delta_j slash T)-1)$. Compare the rounding error with the one from the exponential coupling.
]

#exercise([More marked points])[
  For fixed $q>=3$, use $m=2^a$ and the same $D,i,T$ to find an explicit $c_q$ for which $N=2D+c_q t$ suffices. Explain why the limiting degree remains two for any list containing the three standard frames.
]

#exercise([Vanishing at the boundary])[
  With $m=1$ compute the two-by-two Jacobian of the map in #xr("teich-dominant"). Find its ramification locus. Show that the finite-depth bound uses only the partial weight conditions.
]
]
