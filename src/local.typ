#import "style.typ": *

= Lattices at a prime <ch-local>

#intro[The real filtration tells us how much of an image is visible at each level. At a prime a second question arises. How many factors of $p$ are needed to obtain the visible image integrally? We begin with rules on integer matrices. They imply a change of frame law over the full local field and hence give degrees of filtered lattices.]

== Local degrees <sec-local-degrees>

Keep a calibrated rational rank and its degree $J$ from #xr("J"). We work with anchored presentations on finite experiments. The common label $0$ denotes the flag with all weights zero. Fix a prime $p$ with $v_p (p)=1$.

#defn([A local degree],key:"local-laws")[
  A real function $f$ on the presentations is a local degree at $p$ if it satisfies the following laws. Every source and target of a stated comparison is anchored.

  + *Normalization.* Direct sums add. On the identity matrix with arbitrary flags the value is $sum_i beta_i$. Adding $c$ to all offsets adds $m c$ in $m$ rows.
  + *Domination.* Make a unimodular integer row change, then form integer combinations of columns. Each input used with nonzero coefficient must have the output label and at least the output offset. The resulting degree is at most the original one. The intermediate matrix may lack anchors.
  + *Extensions.* For a block upper triangular matrix the degree is at least the sum of the two diagonal degrees. The upper right block may be any integral matrix compatible with the anchoring requirement.
  + *Experiments.* Refinement preserves the degree. So does adjoining the same independent flag $y$ to every input, replacing $x_i$ by $x_i ⊕ y$.
  + *Valuation.* On any one column the replacement
    $ (v,x,beta) ↦ (p v,x,beta+1) $
    preserves the degree.
  + *Comparison.* We have $f(s)<=J(s)$.
]

The function $J$ obeys the first four laws and the upper bound. Its version of the valuation law uses offset increment zero and permits any nonzero integer multiplier. For domination, at every height the cut used by a new column is contained in the cut of each input used to make it.

Choose one standard column for each row and call the sum of their offsets $b_0$. Selecting them gives
$ b_0 <= f(s) <= J(s). $
Duplicating any column leaves the degree unchanged. Offsets are monotone and, by common translation, changing the offset vector by $gamma$ changes the degree by at most $m norm(gamma)_infinity$.

#source[The first four laws, including translation, are #raw("v602443") in project 11, #raw("M64137.lean"), lines 151–172. The next two occur in #raw("w988133"), lines 173–185. We formulate the permutation law on the experiment site of #xr("ch-experiments").]

== Two shears <sec-shears>

For lists $C,A,B$ of labeled columns in the same space let commas denote concatenation. Assume $C$ is anchored.

#lem([Diminishing increments],key:"diminish")[
  For $f$ as above or $f=J$,
  $ f(C,A,B)+f(C)<=f(C,A)+f(C,B). $
  In particular, for any fixed list $A$ whose offsets are all decreased by $T$ to give $A_T$,
  $ 0<=f(C,A_T)-f(C) arrow.r 0 quad (T arrow.r infinity), $
  uniformly in the choice of the local degree.
]

#proof[
  Take the direct sum of $(C,A)$ and $(C,B)$ and apply the shear $(u,v)↦(u,u+v)$. From the matched copies $(c,c),(0,c)$ produce $(c,0)$ by subtraction. Keeping the second copy and both remaining lists gives
  $ mat(C,0,A,0;0,C,A,B). $
  Domination bounds the value above by the original sum. The diagonal presentations are $C$ and $(C,A,B)$. The extension law gives the lower bound.

  For convergence, select a standard identity subpresentation $E$ from $C$. The increment is bounded above by
  $ f(E,A_T)-f(E) <= J(E,A_T)-J(E). $
  In the integral for this difference the added steps decrease to zero at every fixed height in rank. For $T>=0$ the integrand is bounded by the integrable difference at zero.
]

#lem([Changing one label],key:"label-control")[
  If one column $(v,x,beta)$ is replaced by $(v,y,beta)$ and all else stays fixed, then
  $ abs(f(s')-f(s)) <= frac(1,2) bb(E) abs(X-Y) <= frac(1,2) d(F_x,F_y), $
  where $(X,Y)$ has the pair law of the two filtrations on their common experiment.
]

#proof[
  Let $B$ be the one-row presentation $(1,x,beta),(1,y,beta)$. Take $s ⊕ B$ and make the shear $(u,z)↦(u+v z,z)$. Using the original $(v,0)$ with label $x$ turn $(v,1)$ of that label into $(0,1)$. Keep $(v,1)$ with label $y$. With the last coordinate first, the extension bound reads
  $ beta+ f(s,(v,y,beta))<=f(s)+f(B). $
  Selecting $s'$ gives $f(s')-f(s)<=J(B)-beta$. The right side is $bb(E) max(X,Y)=bb(E) abs(X-Y) slash 2$ by centering. Exchange the inputs for the reverse inequality and apply Cauchy–Schwarz.
]

These two lemmas have different roles. The first removes auxiliary generators, even for a single experiment. The second transports local degrees between experiments by small changes in a coupling. Both estimates are uniform in $p$.

== The filtration presented by a matrix <sec-padic-matrix>

For each label $x$ define a decreasing family of $Zp$-submodules in $Qp^m$ by
$ Lambda_(s,x) (t)=sum_(j:x_j=x) p^ceil(t-beta_j) Zp v_j. $
Then $Lambda(t+1)=p Lambda(t)$. For each fixed label these are lattices in its column span, which can be zero. The valuation law preserves them. Write $Lambda_u<=P Lambda_s$ if the indicated inclusions hold for every label and every height.

#lem([Inclusion of filtered lattices],key:"integral-order")[
  If $Lambda_u<=P Lambda_s$ for $P in GL_m (ZZ)$, then $f(u)<=f(s)$.
]

#proof[
  First observe that if a column $(q w,x,beta)$ is present with $p$ not dividing $q$, we can adjoin $(w,x,beta)$ at no cost. Adjoin it first at height $beta-N$ and raise it to $beta$ by multiplication by $p^N$. Bézout gives $w$ as an integer combination at that height. Thus the desired increment is bounded by the cost of the low column, which tends to zero by #xr("diminish").

  Suppose $P=I$. To append a column $(w,x,b)$ of $u$, test inclusion at its height. It gives
  $ w in sum_(j:x_j=x) p^(n_j) Zp v_j, quad n_j=ceil(b-beta_j). $
  Choose an integer $a>=0$ so all $a+n_j$ are nonnegative. For some integer $q$ prime to $p$,
  $ q p^a w in sum_(j:x_j=x) ZZ p^(a+n_j) v_j. $
  Indeed take Smith normal form of the integral generating matrix. Membership over $Zp$ supplies the necessary $p$-divisibilities and vanishing in the zero rows. A common multiplier clears the prime-to-$p$ parts.

  Duplicate each used column, then scale the duplicates by $p^(a+n_j)$, raising their offsets to at least $b+a$. The integer combination supplies $(q p^a w,x,b+a)$ at no cost. Delete the duplicates, undo the $a$ shifts on the new column and remove $q$ by the first paragraph. We kept $s$ throughout, so every step was anchored. Adjoin all columns of $u$ this way and select them.

  For a general unimodular $P$, first adjoin $P^(-1) e_i$ for every standard basis vector at a very low offset, all with the same fixed label. Now both systems before and after $P$ are anchored and have equal degree by domination in both directions. Apply the identity case and let the auxiliary offset tend to $-infinity$.
]

Inclusion can be checked by testing every generator at its own height. The converse to this necessary condition follows by multiplying by powers of $p$ and using monotonicity. This finite test will allow changes of frame by $p$-adic matrices.

#lem([Integral changes of frame],key:"Zp-order")[
  The conclusion of #xr("integral-order") holds also for $P in GL_m (Zp)$.
]

#proof[
  Stabilize both presentations by one extra row with a single column $(1,0,0)$ of degree zero. On it use the scalar $(det P)^(-1)$. This preserves the extra lattice and makes the enlarged matrix special linear. We can assume $m>=1$.

  Adjoin to the enlarged source all standard vectors in every relevant label at height $-T$. Its lattices at the target generator heights are now open in the whole space. Thus sending those finitely many generators into the specified lattices is an open condition on the inverse matrix.

  Approximate the enlarged matrix by an integral special linear one satisfying the same inclusions. For this approximation, reduction of special linear matrices is onto over $ZZ slash p^k ZZ$. To see it, eliminate using a unit in a primitive column, row additions and signed interchanges. Determinant-one diagonal matrices are products of two-coordinate blocks $diag(u,u^(-1))$. These are elementary products as well, by multiplying
  $ mat(1,u;0,1) mat(1,0;-u^(-1),1) mat(1,u;0,1)
     =mat(0,u;-u^(-1),0) $
  by the inverse of the expression at $u=1$. Lift the elementary factors to the integers. Now use #xr("integral-order") and let $T$ tend to infinity.
]
== Covariance of the degree <sec-determinant>

Call a family full on a finite nonempty set of labels if the columns of each label span the space. Temporarily allow $p$-adic columns with real offsets.

#lem([Choosing a basis],key:"p-greedy")[
  A single full labeled family is presented by any basis of its columns maximizing
  $ sum_(i in B) beta_i-v_p (det V_B). $
  Every full family with finitely many labels and finite presentations can be presented by an anchored integer matrix.
]

#proof[
  Write a column $w$ of offset $b$ in a maximizing basis. By replacing basis vector $i$ with $w$, Cramer's rule gives $v_p (c_i)>=b-beta_i$ for each nonzero coordinate $c_i$ of $w$. This is exactly the membership test at height $b$.

  For each label separately, approximate its basis by a rational basis without changing any lattice. There are only finitely many cuts modulo a shift by one, and each has open stabilizer. Clear denominators, increasing the offset of each column by the valuation of its multiplier. Finally adjoin standard basis vectors at a sufficiently low common offset in one label. These additions are redundant.
]

#thm([Determinant law],key:"local-covariance")[
  For an arbitrary $P in GL_m (Qp)$ the local degree satisfies
  $ Lambda_u<=P Lambda_s quad ==> quad f(u)<=f(s)-v_p (det P). $
  Equality of families gives equality of the two numbers.
]

#proof[
  Let $D=diag(p,1,dots,1)$. Choose a first standard column of $s$ with label $x$ and offset $a$. Use the columns $D v_j$ except that the chosen column is written as $e_1$ of offset $a-1$ with its original label. We obtain an anchored $s'$ presenting $D Lambda_s$.

  To compute its value, take the direct sum of $s$ and one extra coordinate with $(1,x,b)$ where $b<=a-1$. On the row space make the unimodular change
  $ (u,w) ↦ (u_1,p u_1+w,u_2,dots,u_m). $
  In the lower block the extra column supplies the first standard vector. For the new top row we need an isolated standard vector at offset $b+1$. To obtain it, duplicate the extra column and scale the duplicate by $p$, with the offset increase, *before* the row change. Subtract this transformed duplicate from the transformed original first standard column. The latter is also retained. This simultaneous row and column operation is permitted by domination.

  With the new isolated vector first, the matrix is upper triangular by blocks. The bottom presentation consists of the transformed original columns in the lower rows and the extra standard column at height $b$. Its lattices agree with those of $s'$. Applying #xr("integral-order") in both directions and using the extension inequality gives
  $ f(s)+b >= (b+1)+f(s'). $
  Thus multiplying this row by $p$ decreases the degree by at least one. Repeat for every other row. The final family $p Lambda_s$ is also obtained by lowering every offset by one. Its degree is exactly $f(s)-m$. All the inequalities must be equalities.

  For full families, #xr("p-greedy") allows us to use any intermediate family. We now have covariance under positive diagonal powers, their inverses and $GL_m (Zp)$ by #xr("Zp-order"). Elementary divisors give every $P$ as a product of these matrices. Inclusion in such a transformed family is handled by #xr("integral-order").

  In general add all standard vectors at height $-T$ in every relevant label of the source. The target is still contained in the transformed family, which is now full. Apply the result and send $T$ to infinity by #xr("diminish"). The reverse change of basis proves the equality assertion.
]

#cor([The determinant formula in one label],key:"local-single")[
  For a common label on all columns,
  $ f(s)=max_B (sum_(i in B) beta_i-v_p (det V_B)),
    quad J(s)=max_B sum_(i in B) beta_i $
  over nonsingular bases of columns.
]

#proof[
  The first formula follows by acting on a labeled identity presentation with the maximizing basis matrix of #xr("p-greedy"). For the second, order the columns by decreasing offset and retain each that increases their rational span. Every discarded column is a combination of earlier ones whose cuts contain its own at every height. The retained basis gives the sum of the offsets by centering. It maximizes that sum because it attains the full possible rank in each initial segment.
]

#ex([Loss at a change of basis])[
  Give the columns of
  $ mat(1,1,0;1,-1,1) $
  a common label and offsets $0,0,-c$ with $c>0$. The first two columns form the unique maximizing real basis. They span an index-two lattice. At odd primes $f=0=J$. At two the degree is $max(-1,-c)$, since the last column can replace either of the first two. Thus the loss grows linearly until $c=1$ and is then constant. The alternative generators matter even when they do not enter the maximizing real basis.
]

== Filtered spaces with several labels <sec-local-objects>

Fix a finite set of labels on one experiment. Consider finite-dimensional $Qp$-spaces $E$ furnished, for each label, with a lattice filtration of the form in #xr("sec-padic-matrix") on a subspace. Require these subspaces together to span $E$. A morphism is a linear map carrying every cut into the corresponding cut. Direct sums are taken one label at a time.

#prop([Degree relative to a volume form],key:"local-object")[
  A choice of coordinates on the determinant line of $E$ gives a well-defined degree of such an object. It extends $f$, is additive on direct sums with the product coordinates and increases under inclusion of the filtrations in a fixed space. If the determinant coordinate is multiplied by $a in Qp^times$ the degree changes by $-v_p (a)$.
]

#proof[
  Choose a basis inducing the given determinant coordinate. In the full case use #xr("p-greedy") and #xr("local-covariance"). In general enlarge every label by adjoining the coordinate vectors at height $-T$. The degrees of these full families decrease to a finite limit. Indeed choose any basis $B$ from the original columns across all labels, with offsets $b_i$. Its family is the image under $B$ of an identity presentation. Applying #xr("local-covariance") with $B^(-1)$ bounds all the enlarged degrees below by
  $ sum_i b_i-v_p (det B). $
  Two auxiliary lattices are contained in integer translates of one another. The limit is therefore independent of their choice, and the determinant law passes to it. Compatible auxiliary bases give additivity and a common choice gives monotonicity. Finally #xr("diminish") identifies the limit with $f$ on anchored integer presentations.
]

This is the first local meaning of the numerical rules. The vector space $E$ is an ordinary space over $Qp$ and every label gives a periodic family of lattices there. A second meaning will emerge when the labels themselves become subobjects in an integral category. That construction measures the loss in the reduction of a linear question.

#exercises()

#exercise([Cut conventions])[
  Show that the filtrations $Lambda_(s,x)$ are left-continuous and find their possible jumps in $[0,1)$. For one row write the degree as the negative integral of the exponent of the lattice over the period $(-1,0]$ when all columns have the same label.
]

#exercise([Two different units])[
  Suppose $q$ is prime to $p$. Show directly by the presentation rules that multiplying one column by $q$ preserves the value when the two presentations are anchored. Explain why no density argument in $ZZ$ with the discrete topology could replace the low column in the proof.
]

#exercise([Elementary divisors])[
  For a matrix $(I ∣ B)$ with $B$ a nonsingular integral square matrix and one common label, put offset zero on $I$ and $t>=0$ on $B$. Show that the local loss is $sum_i min(t,a_i)$, where the $a_i$ are the valuations of the elementary divisors of $B$. Read off their multiplicities from the slopes of the loss.
]
