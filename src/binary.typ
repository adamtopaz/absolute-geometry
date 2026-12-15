#import "style.typ": *

= The line with three marked points <ch-binary>

#intro[The function $x |-> (x,1-x)$ makes the complement of $0,1,infinity$ in the projective line the space of nondegenerate binary choices. Merging three entries yields Cathelineau's four-term relation. Specializing a choice at a prime converts the entropy symbol into a detector of collisions with the three marked sections. This is the first appearance of the radical in the abc problem.]

== A presentation by binary choices <sec-binary>

Let $k$ be a field of characteristic different from two. Put $U=bb(P)^1_k without braces(0,1,infinity)$ and let $E(x)=eta_k (x,1-x)$ for $x in k$. Then $E(0)=E(1)=0$. For the merge defect $q$ in $Krel(k)$,
$ q(a,b) = cases((a+b) E(a/(a+b)) & "if" a+b!=0, 0 & "if" a+b=0.) $
Indeed $q(1,-1)=q(-1,1)=-q(1,-1)$ by homogeneity and symmetry. Thus binary choices generate the full cost module, even for tuples that cannot be grouped using only nonzero partial sums.

#thm([The infinitesimal dilogarithm],key:"cathelineau")[
  The vector space $Krel(k)$ is presented by symbols $chevron.l x chevron.r$ for $x in U(k)$ subject to
  $ chevron.l a chevron.r - chevron.l b chevron.r + a chevron.l b slash a chevron.r
    + (1-a) chevron.l (1-b) slash (1-a) chevron.r=0 $
  for distinct $a,b in U(k)$. The isomorphism takes $chevron.l x chevron.r$ to $E(x)$. In particular
  $ E(1-x)=E(x), quad E(1 slash x)=-E(x) slash x. $
]

#proof[
  Symmetry gives the first identity. For the second merge the triple $(x,1-x,x-1)$ in the two orders. The vanishing of $q(1-x,x-1)$ gives $E(x)+x E(1 slash x)=0$. Merging $(b,a-b,1-a)$ similarly gives
  $ E(a)+a E(b slash a)
     =E(b)+(1-b)E((1-a) slash (1-b)). $
  Inversion now gives the four-term relation.

  Conversely denote the formal generator by $e(x)$, extending by zero at zero and one. Subtracting the relations at $(a,b)$ and $(1-a,1-b)$ shows that $e(x)-e(1-x)$ is constant on $U(k)$. Its value is zero at $1 slash 2$. Put $D(x)=e(x)+x e(1 slash x)$. Adding the relations at $(a,b)$ and $(b,a)$ gives
  $ a D(b slash a)+(1-a)D((1-b) slash (1-a))=0. $
  For distinct $x,y in U(k)$ take $a=(1-y) slash (x-y)$ and $b=a x$. These belong to $U(k)$ and are distinct. Thus $D(x) slash (1-x)$ is constant. Its value at $-1$ is zero, which also handles the field with three elements directly.

  Use $e$ in the formula for $q$ at the beginning of this section and call the result $C$. It is symmetric, homogeneous and zero on the axes. To check
  $ C(a,b)+C(a+b,c)=C(b,c)+C(a,b+c) $
  first divide by the total if it is nonzero. When the total is one and the entries and the two intermediate sums are nonzero this is the four-term relation just derived, read backwards. A zero entry is immediate. If $b+c=0$ then $a=1$, and the two terms on the left cancel by inversion and symmetry. The case $a+b=0$ follows by reversal. If the total is zero and the entries are nonzero we need $-c e(-a slash c)=-a e(-b slash a)$, again symmetry and inversion.

  Thus $C$ is a homogeneous symmetric cocycle. The square-zero construction of #xr("cost-rep") gives a map from $Krel(k)$ to the presented space sending $q(a,b)$ to $C(a,b)$. Its value on $E(x)$ is $e(x)$, giving the inverse.
]

In characteristic zero this identifies our conormal module with Cathelineau's $beta_2 (k)$, up to the sign convention for its boundary. By #xr("field-seq") the negative of that boundary is
$ E(x) |-> -x tensor x-(1-x) tensor (1-x). $
It is injective and its image is the kernel of $dx log$. A single formula thus links the formal neighborhood of the absolute product, the chain rule for choices and an infinitesimal dilogarithm.

#source[Compare #link("https://arxiv.org/abs/2409.08462")[Im and Khovanov, §4.2] on the entropy cocycle and #link("https://math.uchicago.edu/~bloch/addilog021009b.pdf")[Bloch and Esnault] on the additive dilogarithm. The latter discusses several related groups. Here $beta_2$ always means the vector space with the four-term presentation.]

== A divisor with coefficients in the field <sec-binary-divisor>

Let $K$ be a number field with ring of integers $A$. Apply the homomorphism $K^times arrow.r Div(Spec A)$ of principal divisors to the second tensor factor. For $x in U(K)$ and $y=1-x$ this gives the divisor
$ D(x) = sum_frak(p) d_frak(p) (x) [frak(p)], quad
d_frak(p) (x)=-x v_frak(p) (x)-y v_frak(p) (y). $
It has coefficients in $K$. The kernel of the map from $Krel(K)$ to such divisors is $K tensor_ZZ A^times$, by exactness after tensoring with the flat group $K$. Thus global units are visible in the symbol even when their finite divisors vanish.

#thm([Collision formula],key:"collision")[
  The section of $bb(P)^1_A$ defined by $x$ meets the three marked sections at exactly the primes in the support of $D(x)$. For intersection multiplicity $h>0$ the coefficients are
  #align(center)[#table(
    columns:(1fr,1fr,1fr,1fr),stroke:none,inset:5pt,
    align:center,
    table.hline(stroke:0.7pt+rule),
    [*Section*],[$v_frak(p) (x)$],[$v_frak(p) (1-x)$],[$d_frak(p) (x)$],
    table.hline(stroke:0.45pt+rule),
    [$0$],[$h$],[$0$],[$-h x$],
    [$1$],[$0$],[$h$],[$-h(1-x)$],
    [$infinity$],[$-h$],[$-h$],[$h$],
    table.hline(stroke:0.7pt+rule),
  )]
  The support is unchanged by every permutation of $0,1,infinity$. If $x$ is irrational the table can be inverted given $x$, and even without $x$ the nonzero rational coefficients are exactly the poles with their multiplicities.
]

#proof[
  At each finite place use whichever of $x,x^(-1)$ is integral. These local sections agree on the generic fiber and glue to the asserted section. Its local intersection lengths with $0,1,infinity$ are the positive valuations of $x,1-x,x^(-1)$ respectively. At most one is positive. The non-Archimedean triangle rule with equality at unequal valuations gives the table. Each displayed coefficient is nonzero because $K$ has characteristic zero and $x,y$ are nonzero. If $x$ is irrational the first two sorts of coefficient are irrational, and cannot agree for positive integral multiplicities since that would make $x$ rational. Finally #xr("cathelineau") shows that the two generating permutations scale the divisor by $1$ and $-1 slash x$ respectively.
]

#cor([An integral point criterion],key:"S-unit")[
  For a finite set $S$ of finite primes, the section lands in $U$ away from $S$ exactly when $D(x)$ is supported on $S$. Equivalently $x,1-x$ are both $S$-units.
]

#ex([Loss of the unit information])[
  Take $x=(1+sqrt(5)) slash 2$. Both $x$ and $1-x=-1 slash x$ are units, so $D(x)=0$. In $Krel(K)$ one has $E(x)=(1-2x) tensor x$, nonzero since $x$ has infinite multiplicative order. If $x$ is instead a primitive sixth root of unity then $1-x$ is its inverse and even $E(x)$ vanishes.
]

#prop([The exact zero locus],key:"zero-binary")[
  For an algebraic number $x!=0,1$, $E(x)=0$ if and only if $x^2-x+1=0$.
]

#proof[
  A rational point outside $0,1,infinity$ cannot have both $x$ and $1-x$ in $ZZ^times$. For irrational $x$, the elements $x$ and $1-x$ are linearly independent over $QQ$. Apply two separating rational linear functionals on the first tensor factor of #xr("cathelineau") after passing to $K tensor_QQ (QQ tensor_ZZ K^times)$. Thus $E(x)=0$ forces both entries to be torsion. At a complex embedding they lie on the unit circle and add to one, giving exactly the two roots stated. Conversely they are roots of unity in that case.
]

The same argument works over any characteristic-zero field. In characteristic $p$ the multiplicities in the table can disappear on reduction. It would therefore be incorrect to compute reduced support by first reducing these coefficients modulo each prime.

#exercises()

#exercise([The exceptional prime])[
  Compute the vector space on four-term symbols for $FF_2$, and compare with $Krel(FF_2)$. Identify the step in the binary presentation which fails.
]

#exercise([From symbols to a group cocycle])[
  Write the affine group as pairs $(u,a)$ acting by $t |-> u t+a$. Prove that $((u,a),(v,b)) |-> q(a,u b)$ is a normalized group two-cocycle with values in $Krel(k)$ on which $(u,a)$ acts by $u$.
]

#exercise([Change of field])[
  Under a finite extension of number fields show that $D(x)$ pulls back as a divisor with multiplicities. Give an example where the normalized degree of its reduced support changes.
]
