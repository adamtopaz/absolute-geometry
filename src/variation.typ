#import "style.typ": *

= Higher variations and contact <ch-variation>

#intro[The proof of geometric abc used one section, the determinant of a vector and its derivative. In arithmetic a single choice of two coordinates treats the third marked divisor incorrectly. We will replace that determinant by a linear system on a space of Witt jets. This chapter defines the system geometrically. The next task is to prove that it has sections of small enough degree.]

== Jets with a choice of frame <sec-jet-frames>

Fix a prime $p$, an algebraically closed field $k$ of characteristic $p$ and an integer $m>=1$. Put $P=p^m$. All Witt vectors have length $m+1$. For a $k$-algebra $S$ the letters $A,B,X,T,Y,Z$ used as vector arguments denote elements of $W_(m+1)(S)$. Operations between them are Witt operations. The polynomial ring of a pair $A,B$ is
$ cal(R)_m=k[A_0,dots,A_m,B_0,dots,B_m]. $
Use the integer weight $p^j$ on digit $j$ and the *normalized weight* $p^j slash P$ of #xr("sec-jets-weight"). We write $w$ for integer weight and $|I|_w=w(I) slash P$ for the normalized weight of a multi-index. For a vector label such as $A$, $w_A$ counts only the digit variables of that vector.

Let $V_m$ be the open set of the affine space of pairs where $A_0,B_0$ generate the unit ideal. It is the jet scheme of the punctured affine plane. On $V_m$ the multiplicative group acts by
$ u dot (A,B)=([u]A,[u]B), $
using the Teichmüller lift of #xr("witt-ring"). It scales digit $j$ by $u^(p^j)$. There are two quotients of interest,
$ V_m arrow.r cal(T)_m arrow.r J_(m+1) (bb(P)^1)_k. $
The first forgets Teichmüller scaling, and the composite forgets all Witt unit scaling. Each has an evident reduction to the ordinary projective line over $k$. Write $pi:cal(T)_m arrow.r bb(P)^1_k$ for that map on the intermediate quotient.

#prop([The space of frames],key:"frame-space")[
  The intermediate quotient is a scheme, and $cal(T)_m arrow.r J_(m+1) (bb(P)^1)_k$ is a torsor under the group of Witt units with first digit one. For $l>=0$,
  $ H^0 (cal(T)_m,pi^* ox(l)) iso (cal(R)_m)_(w=l). $
]

#proof[
  On $B_0!=0$ there is a unique Teichmüller scaling with $B_0=1$. One can then use $A slash B$ and the normalized $B$ as coordinates. The first is an arbitrary Witt vector and the second is an arbitrary unit with first digit one. The other chart uses the inverse ratio and the normalized $A$. The two descriptions glue and exhibit the torsor. The group in question is the kernel of reduction of units, split off by the Teichmüller map.

  A section on the intermediate space is a regular function on $V_m$ transforming by $u^l$, as one sees in the two trivializations. Every regular function on $V_m$ extends uniquely to the whole affine space. Indeed the intersection of the two polynomial rings localized at $A_0$ and at $B_0$ inside their fraction field is the original ring, by coprimality. Equivariance now means homogeneity of integer weight $l$.
]

This distinction of quotients is important. A change of frame with higher unit digits may alter a polynomial in the digits. Only the weight under Teichmüller scaling is prescribed. Thus we have a line bundle on a frame space above the projective jets. An integral pair with at least one unit coordinate determines a point of this space at each prime.

== Marked divisors and ramified covers <sec-ramified-contact>

A frame is a matrix $g in GL_2 (W_(m+1)(k))$. Write
$ Q_g (X,T)=Q(g (X,T)^top) $
for the polynomial in the new coordinates. The marked divisor in this frame is $X=0$ on the original plane. We care especially about the three substitutions
$ (A,B)=(X,T), quad (T,X), quad (X-T,T). $
Their marked linear forms on the original coordinates are $A,B,C=A+B$. They give $0,1,infinity$ for the cross-ratio $A slash C$. Each frame transformation commutes with simultaneous Teichmüller scaling, so preserves the integer weight.

For $e>=1$ impose a contact of order $e$ by pulling back along
$ (Y,Z,T) |-> (X,T)=(Y^e Z,T). $
Geometrically this is the map on jets induced by the indicated ramified monomial map before taking jets. Define
$ v_(g,e) (Q)=frac(1,P) ord_(Y_0) Q_g (Y^e Z,T), $
with infinity on the zero polynomial. The order is taken along the prime divisor $Y_0=0$ of the source of the substitution. For a nonzero $Q$ the value is finite, as is seen by setting $Y=1$.

#defn([Sections with prescribed variation],key:"sections-contact")[
  Fix a list of $q$ frames $g_v$. For integers $N,D,i>=0$ let $cal(V)_m (N,D,i)$ consist of polynomials $Q$ homogeneous of normalized weight $N$ such that for each frame
  + every monomial of $Q_(g_v)$ has $w_X >= (D+i)P$,
  + $v_(g_v,e) (Q)>=(e-1)D$ for every $e>=1$ prime to $p$.
]

The first condition measures order at the origin of the entire block of digits of $X$, in their weighted grading. It supplies an extra margin $i$ in the construction. The second is the exact multiplicity gain of the $D$th power of the ordinary Wronskian in #xr("wronskian-abc"). For the first two of the three frames every monomial must therefore have each partial normalized weight at most $N-D-i$. In particular $N>=2(D+i)$ if the space is nonzero.

#prop([Products and restriction],key:"contact-algebra")[
  These spaces are vector spaces and their products satisfy
  $ cal(V)_m (N,D,i) cal(V)_m (N',D',i')
     subset.eq cal(V)_m (N+N',D+D',i+i'). $
  For a normalized weighted homogeneous section on a pair, membership in the second condition is unchanged by replacing the second frame coordinate by $a X+b T$ with unit $b$, or the first by a constant Witt unit multiple.
]

#proof[
  Each lower bound on order cuts out a vector space, and orders add on products in the polynomial domain. For the coordinate change the pullback sends $T$ to $a Y^e Z+b T$, an automorphism in the free variable $T$ preserving the divisor $Y_0=0$. A unit factor in the first coordinate is absorbed into $Z$. Both changes are reversible.
]

The two conditions are defined before any arithmetic point is chosen. Once we pull back to a factorization of the three sections, the conditions express divisibilities common to all points satisfying that factorization.

== Coordinates on the group of units <sec-unit-coordinates>

Let $U=(1,u_1,dots,u_m)$ be a variable unit with first digit one. Expand
$ Q_g ([x] U^e,T)=sum_(c,alpha,b,beta)
    a_(c alpha b beta) x^c u^alpha T_0^b T_+^beta, $
where $T_+$ denotes the last $m$ digits. For a multi-index of positive digits set $w(alpha)=sum_(j=1)^m p^j alpha_j$. Every exponent $c$ is the original $X$-weight of its contributing monomials. For a homogeneous section of weight $N P$ we have $c+b+w(beta)=N P$.

#thm([A monomial test for logarithmic contact],key:"contact-frame")[
  If $p$ does not divide $e$, then
  $ P v_(g,e) (Q)=min_(a_(c alpha b beta)!=0) (e c-w(alpha)). $
  For $e=1$ every monomial has $w(alpha)<=c$.
]

#proof[
  For necessity set $Z=1$ and write $Y=[y] U_Y$ after inverting $y=Y_0$. Then $(U_Y)_j=Y_j slash y^(p^j)$ for $j>0$. Each monomial in the displayed expansion becomes
  $ y^(e c-w(alpha)) Y_+^alpha T_0^b T_+^beta. $
  Distinct terms stay distinct since $e>0$ and $alpha,b,beta$ are visible. Specializing $Z$ to one can only increase order. For $e=1$, substitution of $[x] U$ scales $X_j$ by $x^(p^j)$ and the assertion follows directly.

  For sufficiency also invert $z=Z_0$ and write $Z=[z] U_Z$. The group of units with first digit one has a polynomial inverse to the $e$th power map. Indeed its elements are $1+v$ in a nilpotent ideal whose $(m+1)$st power vanishes. On each successive quotient by powers of that ideal raising a unit to the $e$th power acts by the invertible integer $e$ on the additive layer. Equivalently the whole group has exponent dividing some power of $p$, by the binomial theorem, so a single positive integral power gives the inverse. Thus
  $ Y^e Z=[y^e z](U_Y U_Z^(1 slash e))^e. $
  In digit $j$ of $U_Y U_Z^(1 slash e)$ the pole in $y$ has order at most $p^j$, by homogeneity in the first input of a product, #xr("jet-homogeneous"). Consequently each term has order at least $e c-w(alpha)$. Localizing in $z$ changes no order at the prime $y$. This proves sufficiency and equality.
]

#source[In project 11 the change of frame and the substitution $[x]U^e$ are #raw("M53904.w586601") and #raw("M53904.w667821"). The inequality #raw("w311122") there reads $g+w(alpha)<=e c$ in these coordinates. See also #raw("M84377.lean"). The strict unit coordinates separate the order on the base from the possible poles of higher digits.]
== Differentiating a section <sec-differentiate-section>

#prop([Loss of contact],key:"loss-contact")[
  For every digit multi-index $I$ and every $e>=1$,
  $ v_(g,e) (D_I Q)>=v_(g,e) (Q)-(e+m)|I|_w. $
  In the original frame each upper bound on a partial weight falls by the corresponding partial weight of $I$.
]

#proof[
  Write $y=Y_0$. The element $[y]-Y$ belongs to $L^1$, whose $(m+1)$st power vanishes. Expanding $(Y+([y]-Y))^(e+m)$ shows that
  $ [y]^(e+m)=Y^e H $
  for a Witt vector $H$ polynomial in the digits of $Y$. Let $S$ be a pair of independent Witt increments. Write $g^(-1) S=(S_1',S_2')^top$. Then
  $ g binom(Y^e Z,T)+[y]^(e+m) S
     =g binom(Y^e (Z+H S_1'),T+[y]^(e+m) S_2'). $
  Here the columns denote pairs of vectors. Evaluating $Q$ on the right preserves divisibility by $y^(P v_(g,e) (Q))$, since it merely specializes the free variables $Z,T$. On the left, the coefficient of $S^I$ is
  $ y^((e+m) w(I)) (D_I Q)_g (Y^e Z,T). $
  Compare the powers of $y$ and divide by $P$. The last assertion follows block by block from #xr("witt-contact").
]

For example, suppose we take derivatives of normalized weight at most $b$, followed by Taylor expansion with respect to an equation error of weight less than one. Every resulting coefficient of a section in #xr("sections-contact") has contact at least
$ (e-1)D-(e+m)(b+1). $
When $b=4m+3$, the subtracted term is bounded by $4e(m+1)^2$ for every $e>=1$. The same numerical allowance works at every prime.

#source[The exact loss $e+m$ occurs in #raw("M53904.w397761"), proved by #raw("M68349.w312812"). The earlier system #raw("M01690.w516496") also measures partial degrees and imposes the three ramification conditions, in a different normalization.]

== A second filtration <sec-second-weight>

We must count the coefficients of a section and the simultaneous linear conditions on it. Counting all variables equally loses the gain that one needs from higher digits. Assign to a digit variable $X_j$ the additional integer weight
$ h(X_j)=j p^j. $
Extend $h$ additively to monomials and by the maximum to nonzero polynomials. Give the first digits weight zero. The substitution $X=[x] U^e$ gives weight zero to $x$ and weight $j p^j$ to $u_j$.

#lem([The digit filtration],key:"digit-filtration")[
  Each of the following operations sends a monomial to a polynomial of at most its $h$-weight.
  + A linear change of Witt coordinates with constant coefficients.
  + Replacing a vector by a product of any finite number of independent Witt vectors, giving digit $j$ in each factor weight $j p^j$.
  + The substitution $X=[x] U^e$ for any positive integer $e$.
]

#proof[
  For a linear change, digit $j$ is homogeneous of $w$-weight $p^j$ in digits of indices at most $j$. Hence its $h$-weight is at most $j p^j$. This includes addition.

  For a product first write each vector as the Witt sum $sum_a V^a [X_a]$. This identity follows from the ghosts over the integral polynomial ring. Expand by distributivity. For a summand with chosen indices $a_1,dots,a_e$, its digit $l$ vanishes if $sum a_i>l$ by the multiplicative filtration of #xr("sec-ghosts"). Otherwise it has $w$-weight $p^l$ separately in the variable of each factor by #xr("jet-homogeneous"). Its $h$-weight is therefore at most
  $ p^l sum_i a_i <= l p^l. $
  Now add the summands, using the first assertion. This proves the product claim. Identify the $e$ factors to take the power of $U$, specialize their first coordinates to one, and scale by $[x]$. None of these operations increases $h$.
]

The first weight $w$ enforces projective degree. The second measures how far a monomial reaches up the tower of digits. Both the frame change and the expansion detecting a contact preserve the increasing filtration by the second weight. We can therefore compare the dimensions of spaces of variables and conditions at *each* level of this filtration.

#source[The weights $w$ on positive digits and $h$ are #raw("M82031.v645221") and #raw("M82031.v739766"). The filtration estimates correspond to #raw("M53904.w380513") and #raw("M53904.w362693").]

#problems[
#exercise([The first frame space])[
  For $m=1$ write down the transition functions of $cal(T)_1$ on the two standard opens of $bb(P)^1$. Identify the rank-two vector bundle, the line acting by strict units, and the resulting quotient bundle.
]

#exercise([An exact pole])[
  At length two calculate the pole test for $Q=X_1^a X_0^b$ in the identity frame. Compare the answers for $e$ prime to $p$ and $e=p$ by evaluating the product with a free $Z$.
]

#exercise([The two weights])[
  Take the product of two Witt vectors at length three. Give examples of terms in the last digit for which the $h$-bound is an equality and terms for which it is strict. Explain why separate $w$-homogeneity alone would give an insufficient bound.
]
]
