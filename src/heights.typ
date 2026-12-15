#import "style.typ": *

= Height and reduced support <ch-heights>

#intro[The degree of the entropy divisor of a binary probability is at most $log 2$. Its positive and negative parts can each have arbitrarily large degree. For primitive rational points, the first of these large numbers is precisely the height. We now express a Diophantine inequality in terms of the data retained before one takes a real entropy.]

== Heights from local readings <sec-ht>

For the number field $K$ of degree $d$ use the functions $lambda_v$ of #xr("sec-local-logs"), extended by the value $-infinity$ at zero. Define the logarithmic height of $P=(x_0:dots:x_N)$ by
$ h(P)=frac(1,d)sum_v max_i lambda_v (x_i). $
The convention on embeddings counts a pair of complex conjugates twice. Write $h(x)=h(x:1)$. Scaling a tuple changes the sum by a product formula and hence leaves it unchanged.

#prop([Basic properties],key:"h-basic")[
  The height is nonnegative and unchanged by field extension. For $x!=0$, $h(1 slash x)=h(x)$ and $h(x^m)=abs(m)h(x)$ for $m in ZZ$. In general
  $ h(x y)<=h(x)+h(y), quad h(x+y)<=h(x)+h(y)+log 2. $
  A primitive integral tuple representing a rational point has height $log max_i abs(x_i)$.
]

#proof[
  Scale a nonzero coordinate to one. Then every local maximum is nonnegative. Above a finite prime the logarithmic values scale by $e f$ for a place of ramification index $e$ and relative residue degree $f$. These factors sum to the extension degree, and every embedding admits that many extensions in total. Thus normalization gives invariance. The reciprocal interchanges coordinates. The remaining assertions follow from the local product rule and triangle inequalities, the latter costing at most $log 2$ at an embedding and zero at a finite prime. A primitive tuple has zero local maximum at every finite prime.
]

For a point $x$ of the affine line this gives
$ h(x)=cdeg_K (x)_infinity + frac(1,d)sum_sigma log max(1,abs(sigma(x))), $
where $(x)_infinity$ is the effective polar divisor on $Spec ox_K$. Thus #xr("collision") recovers the entire finite contribution from $D(x)$ for irrational $x$. A nonconstant unit may still have positive height.

#thm([Northcott finiteness],key:"northcott")[
  Algebraic points in $bb(P)^N$ of bounded degree over $QQ$ and bounded height form a finite set.
]

#proof[
  It suffices to treat one coordinate at a time after scaling one to one. Deleting coordinates cannot increase the local maxima. Suppose an algebraic number $x$ has degree $e$ and conjugates $x_1,dots,x_e$. Consider the monic polynomial $product_i (T-x_i)$ and its coefficient vector as a rational projective point. At a finite place of a splitting field every coefficient has logarithmic size bounded above by $sum_i max(0,lambda_v (x_i))$. At an embedding add at most $e log 2$ to account for the binomial number of summands. All the $h(x_i)$ equal $h(x)$ by conjugacy, so the coefficient vector has height at most $e(h(x)+log 2)$. The primitive integral vector is therefore bounded, and only finitely many polynomials and roots occur.
]

#cor([Height zero])[
  A nonzero algebraic number has height zero exactly when it is a root of unity.
]
#proof[
  If the height is zero, all its positive powers have bounded degree and height zero, so two powers agree. The converse follows by taking a power equal to one.
]

#source[For the general theory of heights compare #link("https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf")[Silverman, _Canonical Heights on Abelian Varieties_, §4]. Here the normalization is forced on finite divisors by #xr("norm-degree").]

== Four sections and their collisions <sec-four-points>

Three distinct labeled points on a projective line over a field have a unique projective coordinate sending them in order to $0,1,infinity$. Indeed a ratio of linear forms vanishing at the first and third is determined up to scale, and the second point fixes that scale. A fourth distinct point is therefore a parameter $x in U$. This is the cross-ratio description of the space $M_(0,4)$.

Over a local ring the same construction works when the first three sections are pairwise disjoint. The two linear forms are a basis since their determinant is a unit. At the second section their values are units, so the ratio can be normalized. Uniqueness glues over the base. Thus we have an ordinary geometric interpretation of the family of nondegenerate binary operations.

For $x=a slash c$ with coprime positive integers $a,c$ and $a<c$ write $b=c-a$. Use the homogeneous coordinate $X slash Y$ and specify sections by kernels of primitive rows. The four rows are
$ u_0=(1,0), quad u_1=(-1,1), quad u_infinity=(0,1), quad u_x=(c,-a). $

#prop([Integral cross-ratio],key:"four-row")[
  The pairwise intersections among the first three sections are empty. The intersections of the fourth with the first three are $Spec(ZZ slash a)$, $Spec(ZZ slash b)$ and $Spec(ZZ slash c)$ respectively. These are exactly the arithmetic loci of failure of a configuration of distinct points.
]

#proof[
  A primitive row over $ZZ$ has a primitive kernel generator. Evaluate another row on this generator. Up to sign the result is their determinant, whose vanishing cuts out the intersection on the first section. The determinants among the first three are units. The other three have absolute values $a,b,c$ in the stated order.
]

Denote these three effective intersection divisors by $D_0,D_1,D_infinity$. Their supports are disjoint by the coprimality assumptions. The reduced divisor of their union counts each intersecting prime once. For any positive integer $N$ put $rad(N)=product_(p | N) p$ with $rad(1)=1$, taking the product over distinct primes for $N>=1$.

== Two sizes of an entropy divisor <sec-abc-reformulation>

For a rational divisor $D=sum d_p [p]$ let $D^+,D^-$ denote its Jordan decomposition, so $D=D^+-D^-$, both terms are effective and their supports are disjoint. Write $D_"red"$ for the reduced divisor supported where the coefficient of $D$ is nonzero, regardless of its sign.

#thm([Arithmetic of a binary law],key:"binary-height")[
  Let $x=a slash c$, $y=b slash c$ with $a,b>0$, $a+b=c$, $gcd(a,b)=1$. In $Krel(QQ)$ we have
  $ E(x)=D(x)=[c]-x[a]-y[b]. $
  Consequently
  $ D(x)^+ &= D_infinity, quad D(x)^- = x D_0+y D_1, \
    cdeg D(x)^+ &= h(x)=log c, \
    cdeg D(x)_"red" &= log rad(a b c), \
    cdeg(D(x)^+ + D(x)^-) &= 2 h(x)-H(x,y), $
  where $H(x,y)=-x log x-y log y$. The symbol determines the unordered pair of probabilities and the primitive triple up to interchange of $a,b$.
]

#proof[
  Expand the two logarithmic divisors in #xr("kz"). The coefficients of $[c]$ add to one, and disjoint supports give the first three conclusions by #xr("four-row"). The difference of the two degrees is Shannon entropy, proving the last identity. As a function of $x in (0,1 slash 2]$ the entropy is strictly increasing since its derivative is $log((1-x) slash x)$. Thus its value determines the smaller entry uniquely. Reduction to lowest terms recovers the integers.
]

#ex([Cancellation on a bounded interval])[
  Take $1+8=9$. The divisor $D=2[3]-8 slash 3 [2]$ has positive degree part $log 9$ and reduced degree $log 6$, while its signed degree is $log 9-8 slash 3 log 2$. More generally $1+(2^m-1)=2^m$ gives height $m log 2$ and signed degree tending to zero. An upper bound on the signed degree of a binary entropy alone cannot control the height.
]

#prop([The form of abc],key:"abc-reform")[
  The usual rational abc assertion is equivalent to each of the following.
  + For each $eps>0$ the function
    $ cdeg D(x)^+ - (1+eps)cdeg D(x)_"red" $
    is bounded above on rational binary probabilities with positive entries.
  + Along any sequence of such probabilities with height tending to infinity,
    $ liminf frac(cdeg D(x)_"red",cdeg D(x)^+) >= 1. $
  + For each $delta>0$ only finitely many such $x$ have
    $ cdeg D(x)_"red" <= (1-delta)cdeg D(x)^+. $
]

#proof[
  By #xr("binary-height") the first bound exponentiates to $c<=C_eps rad(a b c)^(1+eps)$. Divide by the height, let it tend to infinity and then let $eps$ tend to zero for the second statement. Infinitely many exceptions in the third would give a sequence of unbounded height by #xr("northcott"). Conversely take $delta=eps slash (1+eps)$ and absorb the finitely many exceptions into the constant.
]

#memo([Where an estimate is needed])[
  The collision calculation gives the *identity* of the two quantities with height and radical. It does not bound their ratio. Such a bound has to prevent large intersection multiplicities from concentrating at too few primes. The four rows in #xr("four-row") and the polynomials on jets of #xr("ch-jets") will serve complementary purposes in the arithmetic estimates.
]

#problems[

#exercise([Products and Segre coordinates])[
  Prove that the Segre embedding adds heights exactly. For a Veronese embedding of degree $m$ prove the corresponding equality with multiplication by $m$. Interpret the height of four sections as the size of a chosen cross-ratio.
]

#exercise([Permuting the marked sections])[
  Prove that $abs(h(x)-h(1-x))<=log 2$. Show that the normalized degree of the reduced collision divisor over the same number field is invariant under all six changes of cross-ratio.
]

#exercise([Ramified pullback])[
  Let $r_K (x)$ denote the normalized degree of the reduced collision divisor in #xr("collision"). For $L slash K$ finite, prove $r_L (x)<=r_K (x)$ and bound the difference by the normalized degree of the relative different on $Spec ox_L$. Explain the significance of wild ramification.
]
]
