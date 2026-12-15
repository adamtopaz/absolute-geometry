#import "style.typ": *
#let gen=math.op("gen")
#let perf=math.op("perf")

= Frobenius and the perfect line <ch-perfection>

#intro[On the projective line in characteristic $p$, a power map can be totally ramified at every marked point at once. Each local order is multiplied by the degree of the map. The same happens to every slope. Dividing those slopes back by the degree gives an exact meaning to pole orders with denominators that are powers of $p$.]

== The geometric power map <sec-power-map>

Let $K$ be infinite and perfect of characteristic $p>0$. For $q=p^a$ consider
$ pi_q:bb(P)^1_K arrow.r bb(P)^1_K, quad
   (X:Y) |-> (X^q:Y^q). $
This is a $K$-morphism. It is the iterated relative Frobenius with the target identified by the coordinates defined over $FF_p$. On functions we substitute the powers for the variables and leave coefficients fixed. Write $P^(1 slash q)$ for the unique point of $C(K)$ above $P in C(K)$.

#thm([Pullback of a modification],key:"frobenius-modification")[
  Let $E$ be defined by the marked points $P_v$ and integral filtrations $Z_v$. Its pullback is given by $P_v^(1 slash q)$ and $q Z_v$. For the saturated slope filtration of #xr("sec-variational"),
  $ H_(pi_q^* E)=q pi_q^* H_E, quad
    hat(Y)'_(P^(1 slash q))=q hat(Y)_P, $
  where the prime denotes the construction on the source of $pi_q$. This includes the marked points.
]

#proof[
  Choose the lifted parameter by taking the $q$-th roots of the coefficients of the two linear forms. The original parameter pulls back to its $q$-th power by the characteristic-$p$ identity. Relative to a splitting of the input chain the local exponents are therefore multiplied by $q$. Equivalently the condition between $q i$ and $q(i+1)$ is supplied by the cut at $i+1$.

  By #xr("bundle-splitting") a summand of degree $d$ pulls back to one of degree $q d$. The canonical subbundles are thus pulled back with their threshold labels multiplied by $q$. Taking their saturated extensions in the trivial bundle commutes with this pullback. Indeed the pulled-back extensions are subbundles with locally free quotient and the correct generic subspaces. Saturation is characterized by these properties. The fiber identity follows.
]

#cor([Weights with bounded denominators],key:"divided-slopes")[
  For weights in $q^(-1) ZZ$, form the integral modification using $q Z_v$ at $P_v^(1 slash q)$. At $P$ take its extended fiber at $P^(1 slash q)$ with every weight divided by $q$. This is independent of the choice of the common denominator among powers of $p$.
]

#proof[
  Compare two choices by pulling back from the smaller power to the larger one and apply #xr("frobenius-modification").
]

== Coefficients in residue classes <sec-power-classes>

We next extend the pullback to all saturated systems. Use the affine expression $t=X slash Y$ for homogeneous forms. A polynomial $s$ of degree less than $e$ has a unique expression
$ s(t)=sum_(i=0)^(q-1) t^i s_i (t^q), quad
  s_i in W^a[e_i], quad
  e_i=card braces(j:0<=j<e, j equiv i mod q). $
Here the coefficient vectors lie in the representing space of $W^a$.

#defn([Pullback of a system],key:"system-pull")[
  For a saturated system $B$, the system $pi_q^* B$ in index $e$ requires $s_i in B_(e_i)$ for every $i$.
]

#prop([Compatibility with degree and specialization],key:"system-pull-rank")[
  The system so defined is saturated. For a test subbundle it is the section system of the pullback. Moreover
  $ r_(pi_q^* B)=r_B, quad b(pi_q^* B)=q b(B), quad
    (pi_q^* B)(P^(1 slash q))=B(P). $
  In the lifted parameters, $J_(P^(1 slash q),q n)(pi_q^* B)$ is the direct sum of $q$ copies of $J_(P,n)(B)$ in coefficient positions grouped by their residues modulo $q$.
]

#proof[
  Multiplication by $Y$ increases the allowed degree, while multiplication by $X$ moves each residue to the next, with the last passing to the first by multiplication by the downstairs variable. These operations preserve the conditions in the new index. If $l s$ satisfies them for a nonzero linear form $l$, multiply further by $l^(q-1)$. The resulting $l^q$ is a linear form in $X^q,Y^q$ with nonzero coefficient pair. In each residue class this amounts to multiplication by that linear form downstairs. Division there proves saturation.

  At index $q f$ the decomposition is
  $ S_(q f-1)=S_(q-1) otimes_K pi_q^* S_(f-1), $
  via multiplication, and the system is $q$ copies of $B_f$. For a test subbundle, the generic condition on the pulled-back section is exactly the generic condition on each of these $q$ components. This follows from the basis $1,t,...,t^(q-1)$ of $K(t)$ over $K(t^q)$, as seen by separating powers modulo $q$ and clearing denominators. The generic condition determines the section by saturation in the trivial bundle. The indices $q f$ determine all smaller indices by division by powers of $Y$.

  At index $q f$ the defect in #xr("system-degree") is multiplied by $q$, as is the index itself. This gives the rank and degree assertions by passing to the limit. To compute jets we can use the same cofinal sequence of indices. In the lifted local coordinates take the monomials in the lifted linear forms as basis of $S_(q-1)$. The $i$-th such basis vector has affine expression $t'^i$ in that frame, and the lower parameter pulls back to $t'^q$. Truncation to $q n$ coefficients keeps exactly $n$ coefficients in each of the $q$ copies. Taking the increasing suprema proves the formula. The constant term gives the fiber assertion.
]

#lem([Compatibility of operations],key:"pull-operations")[
  Pullback respects meets, saturated joins and direct sums of systems. It is an isometry of the moving lattices and acts on generic scalars by $f(t) |-> f(t^q)$.
]

#proof[
  The assertions for intersection and direct sum follow from the coefficient test. To check saturation of a sum work in index $q f$. A product of linear forms used to clear a denominator downstairs pulls back to a product of linear forms upstairs. A finite list of such multipliers, one per residue, can be replaced by its product. This proves one inclusion of the saturated joins, taking directed suprema. Conversely an upstairs multiplier can be raised to the $q$-th power by further multiplication. It is then the pullback of a product of linear forms downstairs. Separate the residue classes to obtain the other inclusion. Division gives the remaining indices.

  The rank and fiber formulas give isometry. The formula on scalars follows by testing a matrix at the corresponding points in the cofinite limit, as in #xr("moving-field").
]

== The normalization of the local term <sec-power-local>

On a test filtration, $pi_q^* F$ will mean pulling back just the systems, without changing the weights labeling its cuts.

#prop([Scale of the local functional],key:"jet-scale")[
  For every square-integrable $Z$ and finite test filtration by systems $F$,
  $ L_(P^(1 slash q))(pi_q^* F,q Z)=q L_P (F,Z), quad
     b(pi_q^* F)=q b(F). $
]

#proof[
  Use the long-jet formula #xr("long-real") in lengths $q n$. In the residue class $i$ the jet filtration is $J_n F$. The translating filtration there has weights
  $ q Z+(q j+i)=q(Z+j)+i $
  in position $j$. Thus it is $q T_n (Z)+i$. The scalar shift cancels in the difference of the two pairings with $Z$ and with zero. There are $q$ identical differences each multiplied by $q$, and one divides by $q n$. This proves the first identity. Integrate the degree identity in #xr("system-pull-rank") for the second.
]

There are two scalings in the slope problem. Pullback alone multiplies the degree of a moving family by $q$. Scaling the threshold labels by $q$ as well multiplies its integrated degree by $q^2$, exactly the change in the squared norm.

== Passing up the tower <sec-perfect-tower>

The inverse limit of the power maps can be described directly. Glue the two affine schemes with coordinate rings
$ union_(a>=0) K[t^(1 slash p^a)], quad
   union_(a>=0) K[t^(-1 slash p^a)] $
along their common open where $t$ is invertible. The resulting scheme $C^perf$ has bijective Frobenius on both rings. Its $K$-points correspond bijectively to those of $C$. A point $P$ of the starting line has coordinate $P^(1 slash q)$ at level $q$.

Take the direct limit of the ranked lattices by #xr("pull-operations") and complete. The scalar field is now
$ K(t)^perf=union_(a>=0) K(t^(1 slash p^a)). $
Every finite system of scalar operations occurs at some level, so #xr("moving-field") still applies. A level-$q$ family is read at the lifted points, and the generic distance is again the uniform distance. In particular a limit has well-defined values at every original point $P$.

#defn([Two choices of levels],key:"level-convention")[
  In the ordinary construction over an infinite field take just level $q=1$. In the perfect construction take the tower over an infinite perfect field of characteristic $p>0$. Denote either resulting complete lattice in arity one by $cal(M)$, specifying the levels when necessary. For a representative $B$ at level $q$ use
  $ b_0 (B)=b(B) slash q, quad
    l^0_P (B,Z)=q^(-1) l_(P^(1 slash q))(B,q Z). $
  On a finite filtration at one level use $b_0 (F)=b(F) slash q$ and define $L^0_P (F,Z)$ by the same normalization of $L$. These expressions agree after pullback by #xr("jet-scale"). We still distinguish a representative from its family when discussing $b_0$.
]

#source[For relative Frobenius see the #link("https://stacks.math.columbia.edu/tag/0CC6")[Stacks Project, Tag 0CC6]. The power data in project 11 are #raw("M75980.w143928"), with the identity allowed as well. Compare #raw("M48645.w889322.pull"), #raw("M99299.w248917"), #raw("M52771.w816994") and #raw("M57330.w407179"). The inverse powers on the marked points are essential because the power map fixes the coefficient field as a field of scalars.]

#problems[
#exercise([The wrong direction])[
  In a finite subfield of $Fbar_p$ of degree at least three, choose a mark whose $p$-th power differs from its $p$-th root. Write out the pulled-back linear form, its zero and its multiplicity.
]

#exercise([How the test changes])[
  For an integral input $Z$ at a mark $P$, compare $L^0_P (F,Z)$ for a level-one family with the value after pulling that family back and multiplying all its threshold labels by $q$. Which part of the comparison is linear in the labels?
]
]
