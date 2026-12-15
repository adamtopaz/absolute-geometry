#import "style.typ": *

= Divisors and arithmetic differentials <ch-rules>

#intro[The conormal module asks what can be varied multiplicatively while the additive reading is held fixed. For the integers it records a generator at every prime and one small torsion class. Over a field, ordinary Kähler differentials account for the ambiguity in writing a cost as a sum over individual outcomes. In positive characteristic a further class survives even when all ordinary differentials vanish.]

== An integral computation <sec-kz>

Let $p$ range over positive rational primes. The nonzero integers form the product of the sign group and the free commutative monoid on the primes. It follows that
$ B(ZZ)=ZZ[u,(t_p)_p] slash (u^2-1), quad
  u |-> -1, quad t_p |-> p $
under augmentation. Put $d_p=t_p-p$ and $d_-=u+1$ in the conormal module.

#prop([The prime and sign directions],key:"kz")[
  There are natural isomorphisms
  $ Krel(ZZ) & iso (⨁_p ZZ d_p) ⊕ (ZZ slash 2 ZZ) d_-, \
    Krel(QQ) & iso Div(XZ) tensor_ZZ QQ. $
  Under the second isomorphism the basis divisor $[p]$ corresponds to $d_p slash p$.
]

#proof[
  Substitute $u=-1+d_-$ and $t_p=p+d_p$. The sole defining relation becomes $d_-^2-2d_-=0$. Modulo all products of two displacements the only linear relation is $2d_-=0$. Localize by #xr("localization") to obtain the rational formula.
]

For $x in QQ^times$ set $[x]=sum_p v_p (x)[p]$. Here $[x]$ is a divisor, in contrast to a raw monoid entry in #xr("monoid"). The product rule gives $T_x-x=x [x]$ modulo $I_QQ^2$. Thus
$ eta_QQ (a)=-sum_(a_i!=0) a_i [a_i], quad eta_QQ (U_n)=[n], $
where $U_n$ is the uniform law on $n$ outcomes. The integral sign class is visible before rationalization. For example the universal cost at $(1,1,-1)$ is $-d_-$.

#ex([A signed divisor])[
  The law $(2 slash 3,1 slash 3)$ has value $[3]-2/3 [2]$. A coefficient of this divisor can be negative, even for a positive law. It cannot on its own serve as the square of a length. A positive functional on all laws is a much stronger requirement.
]

#prop([Lengths as costs],key:"lengths")[
  Let $M$ be a finite abelian group, viewed either as a torsion sheaf on $XZ$ or as a set with its uniform law. Then
  $ eta_QQ (U_M) = sum_p "length"_(ZZ_((p)))(M_((p))) [p]. $
  This rule is additive on short exact sequences.
]

#proof[
  A composition factor at $p$ has order $p$. Thus the coefficient on the right is $v_p (card M)$. Additivity also follows by conditioning the uniform law on the quotient of a group by a subgroup. All fibers have the same size.
]

For the cokernel of an integral square matrix $V$ of nonzero determinant the divisor is $[abs(det V)]$ by Smith normal form. In rank one the same class is the intersection divisor of the sections $0,n$ of $bb(A)^1_ZZ$. Applied to the coordinate rings of the finite intersections in #xr("ch-cycles"), the formula recovers their degrees after the substitution $[p] |-> log p$.

== Which prime weights are positive? <sec-normalize>

A real-valued rule on $P_QQ$ is determined by a function $L$ on positive integers satisfying $L(a b)=L(a)+L(b)$. Namely take $L(n)=E(U_n)$ and use the divisor formula. Conversely an arbitrary assignment of real weights to primes gives such a rule. The following argument explains why the ordinary degree is preferred.

#thm([Normalization by positivity],key:"padding")[
  If $E$ is nonnegative on all nonnegative rational probability vectors then
  $ E(a)=-c sum_(a_i!=0) a_i log abs(a_i), quad c>=0, $
  for every signed rational choice. The normalization $E(U_2)=log 2$ selects $c=1$.
]

#proof[
  Fix integers $m,n>1$. For large $k$ take
  $ j=floor(frac(k log m-sqrt(k),log n)), quad N=m^k, quad b=n^j. $
  Divide the $N$ equally likely outcomes into $floor(N slash b)$ full blocks of size $b$, leaving the remaining outcomes as singletons. The mass $r$ in full blocks satisfies $1-r < b slash N<=exp(-sqrt(k))$. The cost of the block choice is nonnegative, so the chain rule gives
  $ k L(m)>=r j L(n). $
  Divide by $k$, let $k$ go to infinity, and interchange $m,n$. This gives $L(m) slash log m=L(n) slash log n$. Its common value is nonnegative. The divisor formula gives the asserted result for all signs.
]

#prop([Missing denominators],key:"missing-denom")[
  Let $S$ be a nonempty set of rational primes and $A=ZZ[S^(-1)]$. A real cost rule on $P_A$ is positive on nonnegative choices exactly when its prime weights satisfy, for some $c>=0$,
  $ L(p)=c log p quad (p in S), quad L(p)<=c log p quad (p in.not S). $
  The weight at a prime outside $S$ has no lower bound.
]

#proof[
  By localization a real rule is a linear functional on the same rational divisor space. A nonnegative choice has the form $(r_i slash N)$ with nonnegative integers $r_i$ summing to $N$ and all prime divisors of $N$ in $S$. Its cost is
  $ L(N)-sum_(r_i>0) (r_i slash N) L(r_i). $
  This proves sufficiency by comparison with $c$ times Shannon entropy. For necessity use #xr("padding") with $m$ supported in $S$ and $n$ arbitrary. The full conditional uniform law on $b$ points need not be defined over $A$, but the displayed formula for the block _masses_ still gives the same inequality. Taking both integers supported in $S$ gives the common $c$, and the inequality for arbitrary $n$ gives the upper bounds. For $S$ empty only selectors are nonnegative integer choices, so positivity imposes no condition.
]

== Logarithmic maps and ordinary derivations <sec-field-cost>

Let $k$ be a field with prime field $k_0$ and let $V$ be a $k$-vector space. Write $W=k tensor_ZZ k^times$ and put $b(x)=x tensor x$ for $x!=0$, $b(0)=0$. The two factors in the tensor are written additively and multiplicatively, respectively. Thus $b(x y)=x b(y)+y b(x)$. It gives a cost rule and a map
$ beta:Krel(k) arrow.r W, quad eta_k (a) |-> -sum_i b(a_i). $
Ordinary Kähler differentials give another map
$ dx log:W arrow.r Omega^1_(k slash k_0), quad
  a tensor x |-> a (dif x)/x. $
Recall that $Omega^1$ is the vector space generated by $dif x$ subject to additivity, the product rule and vanishing on $k_0$.

#thm([The field sequence],key:"field-seq")[
  In characteristic zero the sequence
  $ 0 arrow.r Krel(k) arrow.r^beta W arrow.r^(dx log) Omega^1_(k slash k_0) arrow.r 0 $
  is exact. In characteristic $p$ the kernel on the left is an additional copy of $k$, giving
  $ 0 arrow.r k arrow.r^(1 |-> p) Krel(k) arrow.r^beta W
     arrow.r^(dx log) Omega^1_(k slash FF_p) arrow.r 0. $
  Here $p$ denotes the class of $p dot 1$ in $I_k slash I_k^2$.
]

#proof[
  The last map is surjective since $dx log b(x)=dif x$. Its kernel is generated by the additive defects $b(x+y)-b(x)-b(y)$. Indeed in the quotient, $b$ is a derivation and hence induces an inverse from the differential module, as the $b(x)$ span $W$. Those defects are precisely the images of $q(x,y)$ under $beta$.

  To compute the kernel of $beta$, consider the extension $R_E$ of #xr("cost-rep") attached to a functional $E$ on $Krel(k)$. If the extension admits a ring section $s$, then the multiplicative section $mu(x)=(x,0)$ differs from $s$ by a function $d:k arrow.r V$ satisfying
  $ d(x y)=x d(y)+y d(x). $
  Necessarily $d(x)=x ell(x)$ for $x!=0$ with $ell:k^times arrow.r (V,+)$ a group homomorphism. The rule is $E(a)=-sum_i d(a_i)$, so it factors through $beta$. Conversely any such $d$ gives that factorization, and subtracting $d$ from the multiplicative section makes it additive because their merge defects coincide.

  We verify the existence of sections. In characteristic zero every nonzero integer lifts to a unit of $R_E$, so it contains $QQ$. Lift a transcendence basis arbitrarily. Every nonzero denominator has nonzero residue, so this defines a section over the rational function field. Extend it through the separable algebraic extension $k$. For a lifted polynomial $P$ and a lift $x$ of a simple root, $x-P(x) slash P'(x)$ is the unique root with that residue, by the square-zero condition. This gives compatible sections on the finite subextensions.

  In characteristic $p$ the necessary condition $p dot 1=0$ in $R_E$ says exactly that $E$ kills the class of $p$. It also suffices. Choose a $p$-basis $(x_i)$ of $k$, so the finite monomials $x^alpha$ with each exponent below $p$ form a basis over $k^p$. Such a basis comes from a maximal family with the indicated monomials independent. If the field generated over $k^p$ were smaller, an element outside it would have degree $p$ over it and enlarge the family. Lift the $x_i$ arbitrarily to $t_i$. Define
  $ sum_alpha a_alpha^p x^alpha |-> sum_alpha tilde(a_alpha)^p t^alpha. $
  The $p$-th power of a lift is independent of the lift. This formula preserves addition by Frobenius, and multiplication by carrying every exponent $p$ into a $p$-th power coefficient. It is a section.

  Finally the class of $p$ is nonzero. The rule of #xr("defect-map") after passage to a perfect field evaluates to $-1$ on the list of $p+1$ ones. Its universal cost in $Krel(k)$ is $-p$. Since vector-space functionals separate subspaces, the preceding factorization criterion proves the exact sequences.
]

#cor([Two extreme cases],key:"extreme-fields")[
  For $k$ algebraic over $QQ$ one has $Krel(k)=k tensor_ZZ k^times$. For a perfect field of characteristic $p$ one has $Krel(k)=k dot p$. In particular the nonzero rule on $FF_p$ in #xr("defect-map") generates all scalar rules.
]

#proof[
  In characteristic zero the minimal polynomial of each algebraic element has nonzero derivative, so its differential is zero. In a perfect field of characteristic $p$, every unit is a $p$-th power, so $W=0$.
]

#remark[The exact sequence distinguishes the multiplicative product rule from ordinary derivations. In characteristic zero the ambiguity in a functional $ell$ giving the same cost is precisely $ell(x) |-> ell(x)+D(x) slash x$, with $D$ an ordinary derivation. In characteristic $p$ a cost nonzero on $p dot 1$ cannot come from a function obeying the product rule at all.]
== Passing from probabilities to signed choices <sec-complete-positive>

Let $K subset.eq RR$ be a subfield. A rule on probabilities is defined only for nonnegative entries in $K$. We claim that the signed formalism above can be used without making an extra assumption on such a rule.

#prop([Unique signed extension],key:"positive-extension")[
  Every real-valued cost rule on the nonnegative choices of $K$ extends uniquely to a rule on $P_K$. For some group homomorphism $ell:K^times arrow.r (RR,+)$ its value is
  $ E(a)=-sum_(a_i!=0) a_i ell(a_i). $
  Two such homomorphisms differ by $x |-> D(x) slash x$ for an ordinary derivation $D:K arrow.r RR$.
]

#proof[
  For $x,y>=0$ with $x+y>0$ use the merge cost
  $ C(x,y)=(x+y) E(x/(x+y),y/(x+y)), $
  with $C(0,0)=0$. Grouping three outcomes gives the cocycle identity by normalizing by their sum. Homogeneity for nonnegative scalars and symmetry are immediate. Apply the formulas in #xr("cost-rep") to $K_(>=0) times RR$. They give a commutative semiring with cancellative additive monoid. Its additive group completion is therefore a ring containing that semiring. The projection to $K$ has square-zero kernel $RR$, since the difference of two pairs with first coordinate $x$ is $(0,u-v)$.

  The section $x |-> (x,0)$ on nonnegative elements extends multiplicatively by sending $-x$ to the additive inverse of $(x,0)$ for $x>0$. This gives a cost on all of $K$ using the square-zero extension, and its merge costs recover the original rule. The characteristic-zero argument of #xr("field-seq") gives the stated expression.

  If two such expressions agree on nonnegative choices, put $D(x)=x(ell_1 (x)-ell_2 (x))$ for $x!=0$ and $D(0)=0$. Equality on normalized pairs implies additivity of $D$ for nonnegative arguments by clearing their sum. It is odd since a homomorphism to $RR$ kills the sign. Additivity on the whole field follows by subtraction, and the product rule was automatic. Such a derivation contributes zero also on signed choices.
]

#source[For the connection between entropy and homogeneous cocycles compare #link("https://arxiv.org/abs/2409.08462")[Im and Khovanov, §4.2]. For integral arithmetic derivatives compare #link("https://arxiv.org/abs/2106.16165")[Pasten]. The prime-field entropy formula and its chain rule are studied by #link("https://arxiv.org/abs/1903.06961")[Leinster], following Kontsevich.]

#exercises()

#exercise([A torsion rule])[
  Construct the nonzero rule on $P_ZZ$ with values in $ZZ slash 2 ZZ$ that kills every $d_p$ and detects the sign class. Give its value directly in terms of the negative entries.
]

#exercise([A dyadic law])[
  On $A=ZZ[1 slash 2]$ take $L(2)=0$, $L(3)=-1$ and all other weights zero. Verify positivity on nonnegative dyadic laws, and find a rational probability vector on which the extended rule is negative.
]

#exercise([A transcendental parameter])[
  For $K=QQ(t)$ describe the map $dx log$ of #xr("field-seq") using irreducible polynomials and the rational primes. Write an explicit basis for its kernel by eliminating the class of $t$.
]

#exercise([The class of the characteristic])[
  For $k=FF_p (t)$ show that $1 tensor t$ maps to a basis of the Kähler differentials, but $beta$ has a nonzero kernel. Deduce why the description of costs on a perfect residue field needs modification on a function field.
]
