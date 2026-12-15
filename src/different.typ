#import "style.typ": *

= Integral costs and the different <ch-different>

#intro[Over a number field, each cost is the sum of contributions from individual entries. If all costs on integral choices are integral, must those individual contributions be integral too? The obstruction is a finite module. Its order is measured by a different, and the base field is determined by the roots of unity.]

== Two lattices of rules <sec-integrality>

In this chapter $K$ is either a number field or a finite extension of $QQ_p$. Put $A=ox_K$, $mu_K$ equal to its group of roots of unity, and
$ F=cases(QQ(mu_K) & "in the global case", QQ_p (mu_K) & "in the local case"), quad B=ox_F. $
We use the ordinary relative different $Diff_(K slash F)$, the inverse fractional ideal to
$ braces(x in K : Trace_(K slash F)(x A) subset.eq B). $
For a nonzero integral ideal $frak(a)$ write $Nrm frak(a)=card(A slash frak(a))$, with the parentheses meaning the quotient by the ideal.

Let $Leib(A)$ be the $A$-module of maps $d:A arrow.r A$ satisfying $d(x y)=x d(y)+y d(x)$. They necessarily vanish at zero and one. The map
$ j:Leib(A) arrow.r Cost(A,A), quad j(d)(a)=-sum_i d(a_i) $
records their total defects. We impose no continuity conditions on these two modules.

#thm([The integral obstruction],key:"different-index")[
  There is a natural exact sequence of $A$-modules
  $ 0 arrow.r Leib(A) arrow.r^j Cost(A,A)
     arrow.r^partial Der_B (A,K slash A) arrow.r 0. $
  In particular the index of the entrywise integral rules is
  $ [Cost(A,A):j(Leib(A))]=Nrm Diff_(K slash F). $
  In the local case both modules on the left are free of rank $1+[K:QQ_p]$. Their rules are automatically continuous in each arity.
]

We first construct the obstruction in the two cases, then calculate the index. Throughout, a homomorphism $ell:K^times arrow.r K$ takes values in the additive group. Associate to it $d_ell (x)=x ell(x)$ for $x!=0$ and $d_ell (0)=0$.

#lem([The denominator condition],key:"denominator")[
  Suppose a cost on $A$ with values in $K$ is given by $-sum_i d_ell (a_i)$. It takes integral values on every integral choice if and only if
  $ partial_ell:A arrow.r K slash A, quad x |-> d_ell (x) mod A $
  is additive. In this case $partial_ell$ is an ordinary derivation and kills every root of unity.
]

#proof[
  The merge defect on any pair $x,y in A$ is $d_ell (x+y)-d_ell (x)-d_ell (y)$. It is a difference of costs on integral choices. Conversely, repeated merges compute any cost from these defects. The product rule is automatic, and $ell$ kills torsion since $K$ has characteristic zero.
]

== The global obstruction <sec-global-different>

In the global case a cost $E$ with values in $A$ has a unique extension to $K$ with values in $K$. Indeed regard it as a linear map $Krel(A) arrow.r A$, compose with $A arrow.r K$ and localize by #xr("localization"). By #xr("extreme-fields") the extension is given by a unique $ell$. Define $partial E=partial_ell$. It kills $B=ZZ[mu_K]$ by #xr("denominator"), using the cyclotomic integer theorem. The kernel consists precisely of the rules with $d_ell (A) subset.eq A$. A product-rule map on the domain $A$ extends uniquely to its field by extending $x |-> d(x) slash x$ on nonzero elements to the group of fractions. A map in the kernel of $j$ is additive by the merge formula and is therefore zero by separability. This proves exactness except for surjectivity.

#lem([Local division],key:"local-divide")[
  Let $R$ be a discrete valuation ring with field of fractions $K$ and uniformizer $pi$. Given a derivation $D:R arrow.r K slash R$, there is an additive-group-valued homomorphism $h:K^times arrow.r K slash R$ satisfying
  $ x h(x)=D(x) quad (0!=x in R). $
  It is unique on units, and $h(pi)$ may be any solution of $pi h(pi)=D(pi)$.
]

#proof[
  For a unit $u$ set $h(u)=u^(-1) D(u)$. The product rule makes this a homomorphism. Multiplication by $pi$ on $K slash R$ is surjective, so choose the stated value and extend over $K^times=pi^ZZ times R^times$. The identity on $pi^n u$ follows from the product rule.
]

#proof(what:[Surjectivity in the global case])[
  Let $D in Der_B (A,K slash A)$. The canonical decomposition
  $ K slash A iso ⨁_frak(p) K slash A_frak(p) $
  is the decomposition of this torsion module into primary parts. It follows by applying the Chinese remainder theorem to fractional ideals modulo $A$. Only finitely many components of $D$ are nonzero, since $A$ has a finite integral basis. Each component extends to the localization as a derivation, by the quotient rule.

  Apply #xr("local-divide") to each nonzero component, taking zero elsewhere. Their direct sum gives $h:K^times arrow.r K slash A$ satisfying $x h(x)=D(x)$ for every nonzero $x in A$. Roots of unity are units everywhere and are killed by $D$, hence by $h$.

  The group $K^times slash mu_K$ is free abelian. Indeed the valuations map it onto the group of principal fractional ideals, a subgroup of the free abelian group on prime ideals. Its kernel is free abelian by Dirichlet's unit theorem. The sequence splits since the quotient is free. Lift the value of $h$ on each member of a free basis to $K$. This gives a homomorphism $ell:K^times arrow.r K$ with $d_ell (x) mod A=D(x)$. The cost of $ell$ is integral by #xr("denominator") and has the required obstruction.
]

#cor([Possible simple poles],key:"simple-poles")[
  In the global case there is also an exact sequence
  $ 0 arrow.r Hom_ZZ (K^times slash mu_K,A)
    arrow.r Leib(A) arrow.r product_frak(p) frak(p)^(-1) slash A arrow.r 0, $
  where the product is taken over the modules $frak(p)^(-1) slash A$.
]

#proof[
  For an integral $d$ consider $ell(x)=d(x) slash x$ on $K^times$. At $frak(p)$ it is integral on local units by the quotient rule, and on a uniformizer it has at most a simple pole. Its class there is independent of uniformizer and lies in $frak(p)^(-1) slash A$, identified with the corresponding subgroup in $K slash A_frak(p)$. The kernel consists of homomorphisms with integral values. Conversely, given classes $c_frak(p)$, form the homomorphism $x |-> sum_frak(p) v_frak(p) (x)c_frak(p)$ modulo $A$. Each such sum is finite. Lift it by freeness as before. Multiplication by an integral $x$ kills its own denominator classes, giving an integral product-rule map.
]
== The local obstruction and automatic continuity <sec-local-different>

Now $K$ is finite over $QQ_p$. The abstract field $K$ can have derivations over $QQ$ unrelated to its topology. We first show how integrality supplies all the continuity that the argument needs.

#lem([Local units],key:"unit-structure")[
  Writing $d=[K:QQ_p]$, we have a topological group isomorphism
  $ A^times iso mu_K times ZZ_p^d. $
  Every homomorphism $A^times arrow.r (K,+)$ with bounded image is continuous. The ring generated over $ZZ_p$ by $mu_K$ is $B$.
]

#proof[
  Let the residue field have order $q$. The $q-1$ roots of $X^(q-1)=1$ lift uniquely by Hensel's lemma, splitting the reduction of units. The group of principal units is an abelian pro-$p$ group by the filtration by powers of the maximal ideal. It is a $ZZ_p$-module by taking limits of integer powers. The logarithm and exponential series give inverse isomorphisms
  $ 1+p^2 A arrow.l.r p^2 A. $
  With $v_p (p)=1$ this follows from convergence of the logarithm at positive valuation and the exponential for valuation greater than $1 slash (p-1)$. On this smaller ball the linear terms dominate, and composition of the convergent series proves inversion. Thus the principal units have a finite-index free submodule of rank $d$. Apply the structure theorem over $ZZ_p$ and identify the torsion with the remaining roots of unity.

  A homomorphism with bounded image takes the multiples of $p^m$ in the free part into $p^(m-C) A$ for some fixed $C$, which proves continuity. Finally the roots of order prime to $p$ generate the unramified part of $F$ and its integers by the residue field description. Adjoining a primitive root of the remaining $p$-power order generates the integers of the resulting totally ramified extension, by the Eisenstein polynomial $Phi_(p^a)(1+T)$ when that order is $p^a>1$. This gives $B=ZZ_p [mu_K]$.
]

#lem([Recovering a continuous logarithm],key:"recover-log")[
  Every $A$-valued cost $E$ on $A$ is given by a unique continuous group homomorphism $ell:K^times arrow.r (K,+)$ as $E(a)=-sum_i d_ell (a_i)$. Its obstruction $partial_ell$ is $B$-linear, and the assignment $E |-> ell$ is $A$-linear.
]

#proof[
  Form the ring $R=R_E$ of #xr("cost-rep") with kernel $J=A$ and quotient $A$. Since the quotient is $p$-torsion free,
  $ p^n R sect J=p^n J. $
  Thus reduction of the extension modulo $p^n$ is still exact. Taking inverse limits recovers the outer terms, with no loss of exactness since the kernels $J slash p^n J$ have surjective transition maps. Comparing with the original extension shows that $R$ is complete and separated. It is a $ZZ_p$-algebra by completion of its integer map, finite free as a module by the extension sequence.

  Invert $p$. The extension $R[1 slash p] arrow.r K$ has a unique $QQ_p$-algebra section $s$ by finite separability and the simple-root argument in #xr("field-seq"). Subtract $s$ from the multiplicative section $mu(a)=(a,0)$ on $A$. Their difference is a product-rule map $d:A arrow.r J[1 slash p]=K$, and as before it gives $ell$ on $K^times$ and represents $E$.

  In $R[1 slash p] slash J$ taken as a quotient of additive groups, $mu(a)$ modulo $J$ is the inverse image of $a$ under the isomorphism $R slash J iso A$. This assignment is $ZZ_p$-linear. So is $s$, hence $d mod A$ is a $ZZ_p$-linear derivation. By #xr("denominator") and #xr("unit-structure") it kills $B$. Its image has bounded denominators because $A$ is finite over $ZZ_p$. Therefore $ell$ on units has bounded image and is continuous by #xr("unit-structure"). The same holds on $K^times$ by the uniformizer decomposition. At $x=pi^n u$ tending to zero the formula
  $ d(x)=pi^n u (n ell(pi)+ell(u)) $
  tends to zero too, since $n$ is bounded in $ZZ_p$. This proves continuity of each cost.

  Two continuous homomorphisms giving the same cost differ after multiplication by $x$ by an ordinary continuous derivation on $A$. It kills $ZZ_p$ by density and then vanishes by separability. This proves uniqueness, and linearity follows.
]

#proof(what:[Local exactness and rank in #xr("different-index")])[
  Define $partial E=partial_ell$ by #xr("recover-log"). Every integral product-rule map has a continuous logarithm by boundedness on units. Hence the kernel equals the image of $j$ and $j$ is injective as in the preceding proof.

  For surjectivity start with $D in Der_B (A,K slash A)$. Apply #xr("local-divide"). The resulting $h$ on units is continuous. Indeed $D$ has bounded denominators by $ZZ_p$-linearity, hence kills $p^m A$ for some $m$, and the formula for $h$ kills $1+p^m A$. It also kills $mu_K$. On the free $ZZ_p$-module of #xr("unit-structure") a continuous homomorphism is $ZZ_p$-linear. Lift the values on a basis to $K$ and extend linearly. Choose any lift of $h(pi)$. This gives a continuous $ell$ with obstruction $D$.

  Finally an integral product-rule map is freely specified by $d(pi) in A$ and the restriction of $ell$ to the units. The formula on $pi^n u$ is integral for every $n>=1$. Thus $Leib(A)$ is free of rank $1+d$. Once finiteness of the index is proved, $Cost(A,A)$ is a finitely generated torsion-free module of the same rank, hence free.
]

== Calculating the index <sec-calc-diff>

We recall why the different occurs. Let $B' subset A'$ be rings of integers of a finite extension of local fields in characteristic zero. One can write $A'=B'[alpha]$. To see this, take a lift $u$ of a generator of the residue extension with $u^q=u$ for the size $q$ of the upper residue field. If $pi$ is a uniformizer, put $alpha=u+pi$. The powers $alpha^(q^n)$ tend to $u$ by successive powering of a principal unit, choosing a nonzero residue generator. The finite $B'$-module $B'[alpha]$ is closed, so it contains both $u$ and $pi$. Expanding in powers of $pi$ with coefficient representatives from $B'[u]$ proves the claim.

#lem([The derivative of a generator],key:"different-generator")[
  For the monic minimal polynomial $P$ of $alpha$ one has
  $ Omega^1_(A' slash B') iso A' slash (P'(alpha)), quad
    Diff_(A' slash B')=(P'(alpha)). $
]

#proof[
  Differentiate $P(alpha)=0$ in the presentation $B'[T] slash (P)$. This gives the first formula. For the second, let $n=deg P$. Lagrange interpolation on the distinct roots shows that
  $ Trace(frac(Q(alpha),P'(alpha))) =
    "coefficient of " T^(n-1) " in " (Q mod P). $
  For $Q in B'[T]$ this coefficient is integral. The trace pairing between the bases $(alpha^i)_(0<=i<n)$ and $(alpha^j slash P'(alpha))_(0<=j<n)$ therefore has integral entries, zeros for $i+j<n-1$, and ones on the antidiagonal. Its determinant is a unit. Thus the trace dual is exactly $P'(alpha)^(-1) A'$, which proves the formula.
]

#proof(what:[Completion of #xr("different-index")])[
  By the universal property,
  $ Der_B (A,K slash A)=Hom_A (Omega^1_(A slash B),K slash A). $
  In the local case this is the subgroup of $K slash A$ killed by $P'(alpha)$, isomorphic to $P'(alpha)^(-1) A slash A$. Its order is the norm of the different. In the number field case the differential module is finite torsion by separability. Base change to each completed base ring, decomposing the upper algebra into its local factors. Both the differential presentation and the trace dual commute with this flat base change. At each upper prime the target for the finite primary part is the torsion quotient of the completed field by its integer ring, since completion preserves the finite quotients $frak(p)^(-n) slash A$. Apply the local computation and multiply the orders.
]

#ex([Order five],key:"five")[
  Take $K=QQ(sqrt(5))$ and $theta=(1+sqrt(5)) slash 2$. Here $A=ZZ[theta]$, $F=QQ$, and the derivative of $T^2-T-1$ at $theta$ is $sqrt(5)$. The obstruction group has order five. A generator is the derivation $D(theta)=1 slash sqrt(5) mod A$. The global lifting argument produces a rule with integral total cost whose individual contributions cannot all be integral.
]

#ex([Cyclotomic ramification],key:"cyclotomic")[
  For $K=QQ(i)$ the absolute different has norm four, yet $F=K$ and the index in #xr("different-index") is one. A possible defect at $i$ is forbidden by $ell(i)=0$. Over a completion the base must be formed with the roots of unity of that completion. There can be more of them than over the global field.
]

#source[The exact sequence is deduced here from the cost construction. For the classical arithmetic facts see Sutherland's MIT notes on #link("https://math.mit.edu/classes/18.785/2021fa/LectureNotes12.pdf")[the different], #link("https://math.mit.edu/classes/18.785/2021fa/LectureNotes15.pdf")[units] and #link("https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf")[cyclotomic fields]. The behavior of Kähler differentials under base change is in the #link("https://stacks.math.columbia.edu/tag/00RM")[Stacks Project, Differentials].]

#problems[

#exercise([A tame quadratic extension])[
  Let $K=QQ_p (sqrt(p))$ for $p>=5$. Find $F$, compute the two ranks and the index in #xr("different-index"), and give the value of a generating obstruction on $sqrt(p)$.
]

#exercise([The role of the base])[
  For a number field containing no roots of unity other than $plus.minus 1$, show that the index is the absolute discriminant in absolute value. Explain why replacing $F$ by $QQ$ in general would give a false result.
]

#exercise([Local versus global])[
  In $QQ(sqrt(5))$ compare the obstruction after completion at $5$ with its global value. Why does the appearance of new roots of order prime to $5$ in that completion impose no further condition on a derivation?
]
]
