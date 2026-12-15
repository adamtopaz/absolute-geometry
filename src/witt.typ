#import "style.typ": *

= From the first carry to Witt vectors <ch-witt>

#intro[When addition is imposed on the multiplicative symbols $T_a$, information is discarded. To first order we retained it as a chain rule. This chapter follows the whole tower at a prime. Over a perfect base the tower is the Witt ring. A Frobenius correction over imperfect bases explains the precise sense in which Witt digits are observables of our geometry.]

== A divided difference of two powers <sec-divided>

Each positive integer $m$ acts on $B(A)$ by the ring endomorphism
$ psi^m (T_a)=T_(a^m). $
These are the powers used to compare entries in #xr("ch-cycles"). Fix a prime $p$ and put $phi=psi^p$. Since $B(A)$ is free over $ZZ$ and $phi$ reduces modulo $p$ to Frobenius, there is a unique operation
$ delta(b)=frac(phi(b)-b^p,p) in B(A). $
It kills all the symbols $T_a$. The cost of adding them arises from the failure of $delta$ to be additive. Expansion gives
$ delta(b+c)&=delta(b)+delta(c)-C_p (b,c), \
  delta(b c)&=b^p delta(c)+c^p delta(b)+p delta(b)delta(c). $
Here $C_p$ is the polynomial of #xr("defect-map"). Such an operation with $delta(0)=delta(1)=0$ is called a $p$-derivation.

#prop([First carry],key:"first-carry")[
  Suppose $p A=0$. Write $F_* A$ for $A$ with scalar action $a dot v=a^p v$. Reduction of $delta$ on $I_A$ gives a surjective $A$-linear map
  $ partial_p: Krel(A) arrow.r F_* A, quad p |-> 1, quad
  eta_A (a) |-> C_p (a). $
]

#proof[
  Write $I=I_A$. The two identities make the reduction additive on $I$, zero on $I^2$ and Frobenius-semilinear. On $p$ it has value $1-p^(p-1)$ reduced in $A$. On $q(x,y)$ it gives $C_p (x,y)$ since $T_(x+y)=q(x,y)+T_x+T_y$. The same argument works for an arbitrary finite sum.

  For fixed $x in A$ vary $y$ through $FF_p^times$. The resulting values are
  $ sum_(j=1)^(p-1) frac(binom(p,j),p) x^j y^(p-j). $
  The functions $y |-> y^i$ for $1<=i<=p-1$ are a basis for the functions on $FF_p^times$ by the Vandermonde determinant. Thus the coefficient of $y^(p-1)$, namely $x$, is in the image.
]

Over a perfect ring, composing with inverse Frobenius removes the twist. We next explain how to recover the higher carries. Index digits starting at zero, and use $n$ for their *number*.

== Ghost coordinates <sec-ghosts>

Put $w_j (X)=sum_(i=0)^j p^i X_i^(p^(j-i))$. These polynomials are called the ghost coordinates. Over a ring with $p$ invertible the transformation is triangular and invertible. We need its integral content.

#lem([Ghost congruences],key:"ghost-lemma")[
  Let $D$ be a ring without $p$-torsion and $sigma$ a ring endomorphism with $sigma(x) equiv x^p mod p D$. A sequence $(b_j)_(0<=j<n)$ in $D$ is of the form $w_j (x)$ if and only if
  $ b_j equiv sigma(b_(j-1)) mod p^j D quad (1<=j<n). $
  Its Witt coordinates $x_i$ are then unique.
]

#proof[
  If $r equiv s mod p^a$ for $a>=1$, then $r^p equiv s^p mod p^(a+1)$ by the binomial expansion. For $i<j$ it follows that
  $ p^i sigma(x_i)^(p^(j-1-i)) equiv p^i x_i^(p^(j-i)) mod p^j D. $
  Summing proves necessity. Conversely, given the first $j$ coordinates, the congruence says that the residual numerator for $x_j$ is in $p^j D$. Divide uniquely and continue.
]

#thm([The Witt functor],key:"witt-ring")[
  There are unique universal integral polynomials for addition, negation and multiplication on $W_n (R)=R^n$ making the $w_j$ ring maps for every ring $R$. These operations give a functor to rings with natural truncations. The Teichmüller map $[a]=(a,0,dots,0)$ is multiplicative.
]

#proof[
  Work in the integer polynomial ring on two sets of digits, with $sigma$ raising all variables to the $p$-th power. Ghost sequences satisfy the congruences of #xr("ghost-lemma"), and these congruences are closed under addition, negation and multiplication. The lemma gives the required polynomials. All ring identities, including preservation of units and truncation, can be tested on universal variables, where ghosts are injective. The ghost coordinates of $[a]$ are $a^(p^j)$, proving multiplicativity.
]

In particular the first two digits of $X+Y$ are
$ X_0+Y_0, quad X_1+Y_1-C_p (X_0,Y_0). $
The sign is worth remembering. Entropy was defined as one minus the lifted total. The second coordinate of the lifted sum itself is the negative of the carry in #xr("first-carry").

Let $V:W_(n-1) (R) arrow.r W_n (R)$ insert a zero at the beginning. Its ghosts are $0,p w_0,p w_1,dots$. There is also a ring map $F:W_n (R) arrow.r W_(n-1) (R)$ shifting *ghosts* one step to the left. Existence follows by #xr("ghost-lemma") since the shifted congruences are stronger than required. Testing on ghost coordinates proves the identities
$ X=sum_(j=0)^(n-1) V^j [X_j], quad
  F V=p, quad X V(Y)=V(F(X)Y). $
The first identity uses the indicated truncation lengths on the right. The map $V$ is additive.

#lem([The characteristic $p$ formulas],key:"witt-v")[
  Over an $FF_p$-algebra $R$, $F$ raises entries to the $p$-th power and drops the last. Multiplication by $p$ on $W_n (R)$ is $V F$. For $L^i=kerop(W_n (R) arrow.r W_i (R))$ one has $L^i L^j subset.eq L^(i+j)$, with $L^a=0$ for $a>=n$.
]

#proof[
  Over the universal polynomial ring the $i$-th coordinate of $F(X)$ is congruent to $X_i^p$ modulo $p$. Indeed, compare the ghosts of $F(X)$ and $(X_i^p)_i$. Their $j$-th difference is $p^(j+1) X_(j+1)$. Induction, using the binomial congruence in #xr("ghost-lemma") for the earlier digits and then dividing by $p^j$, proves the assertion. Thus in characteristic $p$ the two shifts $F V$ and $V F$ at the appropriate lengths have identical digits. The former is multiplication by $p$.

  Finally $V(X)V(Y)=p V(X Y)$. More generally for $i<=j$,
  $ V^i (X)V^j (Y) = p^i V^j (F^(j-i) (X)Y) $
  by the same ghost calculation. Multiplication by $p^i$ inserts $i$ further initial zeros.
]

It follows in particular that $W_n (FF_p)=ZZ slash p^n ZZ$. The unit has additive order $p^n$ and there are precisely $p^n$ elements. In general the ideal $L^1$ is nilpotent, and an element is invertible exactly when its first digit is.
== Comparing the two towers <sec-w-comparison>

Throughout this section $A$ is an $FF_p$-algebra. Send $T_a$ to $[a]$. This defines a homomorphism $alpha_n:B(A) arrow.r W_n (A)$ with $alpha_n (I_A) subset.eq L^1$. By #xr("witt-v") we obtain a comparison
$ B(A) slash I_A^n arrow.r W_n (A). $
It is canonical, compatible with truncation and multiplicative powers of the symbols. At length two its restriction to $Krel(A)$ is $partial_p$ in the last digit.

#thm([Perfect bases],key:"witt-perfect")[
  If Frobenius on $A$ is bijective, the comparison is an isomorphism for every $n$. Thus the completed ring of the measured neighborhood at such a base is $W(A)=lim_(arrow.l n) W_n (A)$.
]

#proof[
  Write $I=I_A$. In this case $phi$ permutes the basis of the monoid ring and maps $I$ onto itself. Given $b in I$, write $b=phi(c)=c^p+p delta(c)$ with $c in I$. Consequently
  $ I=(p)+I^2, quad I^j=(p^j)+I^(j+1). $
  Modulo $I^n$ every element therefore has an expansion $sum_(j=0)^(n-1) p^j T_(a_j)$ by successive subtraction. In $W_n (A)$ this becomes $sum_j V^j [a_j^(p^j)]$. Every Witt vector is reached exactly once because Frobenius is bijective.
]

#ex([The loss at an imperfect field],key:"imperfect-witt")[
  For $k=FF_p (t)$ the map $partial_p$ is onto a $k$-space of dimension $p$, yet it has infinite-dimensional kernel. Indeed $k tensor_ZZ k^times$ has infinitely many independent generators from the irreducible polynomials, by unique factorization. The space of ordinary differentials has dimension one, so use #xr("field-seq"). Thus $I^2$ need not be the kernel at length two.
]

There is an exact replacement for the powers of $I$. The superscript in $phi^j$ now denotes iteration of the fixed Frobenius lift.

#prop([The corrected ideals],key:"witt-ideal")[
  If $A$ is reduced, then
  $ kerop(alpha_n)=braces(b in B(A) : phi^(n-1) (b) in I_A^n). $
]

#proof[
  Over $B(A)$ apply #xr("ghost-lemma") with $sigma=phi$ to the sequence $b,phi(b),dots,phi^(n-1) (b)$. Denote the resulting Witt digits by $c_i$. The construction is a ring homomorphism by injectivity of ghosts, and sends $T_a$ to $[T_a]$. Thus $c_i$ reduce precisely to the digits of $alpha_n (b)$. If they all lie in $I=I_A$, then
  $ phi^(n-1) (b)=sum_(i=0)^(n-1)p^i c_i^(p^(n-1-i)) in I^n, $
  since $p in I$ and $i+p^(n-1-i)>=n$. Conversely apply $alpha_n$ to the assumed membership. It sends $phi$ to the coordinatewise $p$-th power map, injective since $A$ is reduced.
]

For polynomial rings in jet variables the base field can be enlarged. The next proof gives explicit representatives for all digits at any fixed depth.

#thm([Extraction of a digit],key:"digit-projection")[
  If $A$ contains a finite field $FF_(p^d)$ with $d>n$, $alpha_n$ is onto. In particular over every reduced $Fbar_p$-algebra the quotient by the corrected ideal is exactly $W_n (A)$.
]

#proof[
  Write $q=p^d$, $G=FF_q^times$ and choose $0<=j<n$. In $W_(j+1) (A)$ we have
  $ sum_(u in G) [u^(-p^(d-j)) (1+u x)] = (q-1) V^j [x]. $
  To check the identity first use a variable $X$ over the $p$-adic integers of the unramified extension with residue field $FF_q$, lifting $G$ to the $(q-1)$-st roots of unity. Equivalently one can use the cyclotomic ring generated by a primitive $(q-1)$-st root and reduce at a prime inducing the chosen generator of $G$. This ring has no $p$-torsion.

  In ghost degree $i<=j$ the sum selects exactly the powers $X^a$ of $(1+u X)^(p^i)$ with
  $ 0<=a<=p^i, quad a equiv p^(d-j+i) mod (q-1). $
  For $i<j$ the required exponent is too large. For $i=j$ it is $1$, giving the ghost $(q-1)p^j X$. The bound $p^j<q-1$ ensures uniqueness. The claimed identity follows by reducing the integral identity and specializing $X$.

  Since $q-1$ is invertible modulo $p^n$, a linear combination of symbols realizes any prescribed $j$-th digit with all lower ones zero. Subtract these combinations successively, in order from the lowest digit to the highest.
]

#source[The completion theorem over perfect rings is due to #link("https://arxiv.org/abs/1311.2774")[Cuntz and Deninger]. For the corrected ideals and surjectivity over $Fbar_p$-algebras see #link("https://arxiv.org/abs/1410.5249")[Cuntz and Deninger, §7 and the appendix by Zannier]. We used a roots-of-unity calculation specific to one prime and a fixed length. In using the ordinary monoid ring one can kill $T_0$ at any positive level, since it is an idempotent in $I$.]

The distinction between the two towers is geometrically significant. On perfect test rings the entire measured neighborhood is available in Witt coordinates. On a reduced affine parameter space over $Fbar_p$, the coordinates record exactly the quotient just calculated. Thus one can differentiate polynomials in Witt digits without claiming that these digits detect every infinitesimal deformation of an imperfect ring.
