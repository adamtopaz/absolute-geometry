#import "style.typ": *

= Realizing the two lists by subspaces <ch-relative>

#intro[We have assigned a real number to every matrix with two lists of labels. A calculation with the identity matrix suggests looking for two families of subspaces, one prescribing the inputs and the other specifying how much of the output to ignore. Both families may have infinite total size. We realize them by first imposing finitely many conditions and then passing to a relative dimension.]

== Relative dimension <sec-relative-lattice>

Work over a field $k$. As in #xr("ch-realization"), use distinguished subspaces of the finite powers of a vector space $V$. They contain zero and the full spaces, and are closed under sums, intersections, scalar matrix images and inverse images. Write $S or T=S+T$ and $S and T=S sect T$.

#defn([Relative dimension],key:"relative-system")[
  For two distinguished subspaces of the same arity let $r(S,T) in [0,infinity]$ be the size of $S$ modulo $T$. We require
  $ r(S,T)&=0 quad "if and only if" quad S<=T, \
    r(S,T)&=r(S,S and T)=r(S or T,T), \
    r(S,U)&=r(S,T)+r(T,U) quad (U<=T<=S), \
    r(M S,T)&=r(S,M^(-1) T). $
  We require addition for direct sums of pairs, and completeness for the extended metric $r(S,T)+r(T,S)$, meaning completeness of each component of finite distances.
]

These rules imply the triangle inequality, monotonicity in the first subspace and antitonicity in the second. For example use the join formula to increase the first argument and the meet formula to decrease the second. Then split $r(S,U)$ through $S and T and U$ as in #xr("rank-calculus"). Both lattice operations contract each directed difference. For a meet, bound
$ r(S and H,T and H)=r(S and H,T)<=r(S,T). $
Use the dual formula for a join. The image rule gives the two contractions for images and inverse images. All these arguments work with infinite sizes.

#prop([Working in a finite interval],key:"finite-relative")[
  If $B<=A$ and $r(A,B)<infinity$, then $[B,A]$ is a complete modular lattice with strictly increasing dimension $dim_B S=r(S,B)$. It has
  $ r(S,T)=dim_B S-dim_B (S and T). $
  For unary $A,B$ the corresponding intervals in all powers give a measured system on $A slash B$ of mass $r(A,B)$.
]

#proof[
  The formula follows by nested additivity. Comparing $r(S,T)$ to $r(S or T,T)$ proves modularity of dimension. Completeness and continuity of monotone limits follow by the proof of #xr("lattice-complete"), since the interval is closed and bounded in dimension. On $A slash B$, an image in $m$ coordinates is represented by $M S or B^m$, and an inverse image in $n$ coordinates by $A^n and M^(-1) T$. Thus the image rule passes to the quotient. Setting the second argument equal to zero gives rank-nullity there.
]

#thm([Realization with inputs and negligible outputs],key:"relative-representation")[
  For every rank with labels in preorders $C,D$ as in #xr("two-rank") there is a system as in #xr("relative-system") and increasing families of distinguished unary subspaces $S(c),K(d)$ such that, for any factorization $T=P Q$,
  $ r(Q product_i S(a_i), P^(-1) product_l K(d_l))=N_d^a (T). $
]

We prove the theorem in the next two sections. There is no upper bound in the hypothesis for the rank of a scalar as the two labels vary. In the strip construction even changing only the input height produces unbounded values.

== Finitely many labels <sec-finite-labels>

First let $C,D$ be finite nonempty preorders. Consider all vector spaces $F$ with increasing families $U_c,W_d$ indexed by $C,D$ such that $sum_c U_c=F$. Put $B=⋂_(d in D) W_d$. We interpret linear questions in the quotient $F slash B$, so outputs are identified if every row label ignores their difference.

A presentation consists of a list $a$ of input labels, a matrix $H$ of constraints with row labels $b$, and a matrix $M$ of outputs. It specifies
$ cal(P)(a,H,b,M)=braces(M x mod B : x_i in U_(a_i), (H x)_l in W_(b_l)). $
Here and below reduction modulo a subspace is coordinatewise. Order these expressions by inclusion in every such interpretation. The unary inputs are the images of $U_c$ and the negligible outputs are $W_d slash B$.

Every variable in $F$ can be expressed as a sum of variables from the $U_c$. Equality of two outputs modulo $B$ is imposed by testing their difference with all $d in D$. Thus presentations are closed under all our operations. For example a sum concatenates the variables and adds the outputs. An intersection uses both sets of variables and imposes equality modulo $B$, retaining the first output. For an inverse image introduce unrestricted inputs by the indicated sums and require their image to agree with the old output. In particular the spaces $W_d slash B$ themselves have presentations.

Let $M_*$ repeat each row of $M$ once for each label in $D$, with those labels. We suppress lists on matrices when the labels are clear.

#lem([Elimination with row conditions],key:"two-eliminate")[
  The rule
  $ mu(cal(P)(a,H,b,M))=N(mat(H;M_*))-N(H) $
  is nonnegative, well defined and monotone. It is additive on direct sums and satisfies rank-nullity for scalar matrices.
]

#proof[
  Nonnegativity follows by deleting rows. Suppose a presentation is included in a primed one in all interpretations. Test on the free space with basis the input letters $e_i$ of the first presentation. Let $U_c$ be spanned by the $e_i$ with $a_i<=c$, and $W_d$ by the rows of $H$ with $b_l<=d$, interpreted as linear combinations of the $e_i$. The tuple of all basis letters satisfies the constraints of the first presentation. Inclusion gives primed witnesses in the same space, say $Q e$.

  Membership of each witness in its input space makes $Q$ an allowed column substitution from the original labels into the primed labels. Its constraints give $H' Q=P H$ with $P$ an allowed row substitution. Equality of the two outputs modulo $B$ means that for each $d$ their difference is a linear combination of rows with label at most $d$. Thus
  $ M'_* Q=M_* + R H $
  for an allowed row substitution $R$. Different repetitions of an output may use different combinations. This is the reason to test every row label.

  Start with the block diagonal matrix with blocks $H$ and $mat(H';M'_*)$. Add $Q$ times the first group of variables to the second. Subtract $P$ and $R$ times the first output from the respective groups below. These operations and their inverses respect all labels. Permuting rows gives the matrix
  $ mat(H,0;M_*,M'_*;0,H'). $
  Its rank is at least $N(mat(H;M_*))+N(H')$ by the triangular rule. Compare with the initial sum of ranks to obtain the asserted inequality. Applying it to mutual inclusion proves well-definedness.

  Direct sums concatenate the two presentations. For a matrix $A$, replace $M$ by $A M$ to obtain the image. To obtain the kernel on our subspace put $(A M)_*$ among the constraints. In the combined rank with $M_*$ present, these extra rows are redundant, by row operations separately for each $d$. Subtracting the two baselines proves rank-nullity.
]

Write $S(c)$ for the image of $U_c$ and $K(d)$ for the image of $W_d$ in this language. For a matrix $T$ the size of $T product_i S(a_i)$ is $N(T_*)$. Intersecting with $product_l K(d_l)$ imposes the rows $T$ with their given labels. Its size is
$ N(mat(T;T_*))-N(T)=N(T_*)-N(T), $
since every constraint already occurs with its label. Thus the directed difference is exactly $N(T)$. Rank-nullity gives the assertion for any factorization by #xr("rank-calculus").

The zero presentation has size zero. By applying rank-nullity to subtraction on a direct sum we obtain modularity. The directed difference, quotient by zero distance and completion therefore work just as in #xr("lattice-complete"), with finite mass $mu(F slash B)$ instead of one. The linear identities hold in all interpretations before this passage and hence persist afterwards. The witness proof of #xr("realization") represents the result by actual subspaces. This completes the finite case.
== Arbitrary label sets <sec-all-labels>

#proof(what:[Completion of the proof of #xr("relative-representation")])[
  For infinite label sets take all pairs of nonempty finite subsets, with the componentwise inclusion order. An ultrafilter containing every tail exists by the finite intersection property. Use the finite construction at each index, temporarily putting zero for a label outside the pair. Every assertion about any fixed finite number of the labels then holds on some tail. If either label set is empty all permissible matrices have zero rank, and the zero system suffices.

  Form the product of the distinguished lattices in each arity. For a pair of sequences take the ultralimit of the directed differences in $[0,infinity]$. Addition is continuous on this compact space. All the equalities of relative dimension persist. To see nested additivity before making an identification, use triples of the form
  $ S, quad S and T, quad S and T and U. $
  The contractions persist as well. Quotient by zero symmetric distance. If $r(S,T)=0$, then $S$ has distance zero from $S and T$, giving $S<=T$ in this quotient. Conversely the equality $S=S and T$ gives $r(S,T)=0$.

  Complete each component of finite distances. The relative size of two Cauchy sequences has a limit. Indeed, if a pair on a sufficiently late tail has finite size, the triangle bounds make the sizes on the tail finite and Cauchy. Otherwise all are infinite. Thus the relative sizes are independent of the representatives and the contractions extend all the operations. The identities on nested triples and the test for zero relative size still hold. In particular intervals of finite size have the asserted monotone completeness.

  Finally apply #xr("realization"). Its proof uses only the identities between finite operations, including the projection identities. They hold coordinatewise before the quotient and persist by continuity. We now have actual subspaces for all labels, and the required formula for each matrix holds because it was exact on a tail.
]

#ex([An exponential relative dimension])[
  To see why infinite ambient mass is useful, take a line of inputs $S(c)$ and a line of negligible spaces $K(f)$ with
  $ r(S(c),K(f))=exp(c-f). $
  A commutative model for this one formula uses the quadrant $RR_(>0)^2$ with area, $S(c)=\{(x,y):x<=exp(c)\}$ and $K(f)=\{(x,y):y>exp(-f)\}$. Difference is measured by area outside the second set. The rectangle remaining has exactly the prescribed finite mass. Extending either side length of this rectangle to infinity gives infinite area.
]

== What the numerical ranks determine <sec-bounded-formulas>

In a realization of #xr("relative-representation") write $S_a=product_i S(a_i)$ and $K_d=product_l K(d_l)$. Fix a bottom $B$ which is a nonempty finite meet of unary target spaces. Write $M_B$ for $M$ with each row repeated with the labels defining $B$.

#prop([Sizes above a bottom],key:"bounded-size")[
  Consider
  $ Y=M(S_a and H^(-1) K_d) or B^n $
  with $n$ output rows. Then
  $ dim_B Y:=r(Y,B^n)=N(mat(H;M_B))-N(H). $
  Such spaces are closed under finite sums, intersections and matrix images modulo $B$. They are closed under inverse images intersected with another such space. Consequently their dimensions and relative sizes are intrinsic to $N$. These conclusions extend to limits in finite intervals.
]

#proof[
  The difference of sizes is obtained by first testing all constraints and then testing the $H$ rows alone. By nested additivity it is
  $ r(S_a and H^(-1) K_d,M^(-1) B^n). $
  This is the asserted size by the image rule. All terms subtracted are finite by hypothesis. For closure concatenate the input lists and impose equality modulo $B$ using all its row labels, just as in #xr("two-eliminate"). An inverse image with a bound uses the variables for that bound as the new input. Relative sizes use the difference between the dimension of the first subspace and that of its intersection with the second. Continuity gives the last assertion.
]

#cor([Translation of heights],key:"relative-shifts")[
  In the width-one case, increasing all input heights by $u$ and all target heights, including those defining the bottom, by $v$ multiplies the sizes in #xr("bounded-size") by $exp(u-v)$. In particular common translation preserves these sizes, their order comparisons and every distance between the resulting spaces.
]

#proof[
  Both numerical ranks in the difference are multiplied by the same factor. Order is detected by vanishing of a directed difference.
]

The same conclusions hold in the reversed lattice with $r$ read in the reverse order, interchanging sources and targets and negating heights. More precisely the numerical data there are those of the transposed matrices with swapped lists. The column and row rules exchange roles and the triangular rule follows by reversing the block order. Below we will use bounded calculations in both orders.

#prop([The dual realization],key:"dual-rank")[
  The reversed system is represented by taking annihilators in the algebraic dual $V^*$. In a Euclidean family the resulting rank, with the indicated changes of labels, is again Euclidean.
]

#proof[
  For every distinguished $X<=V^n$ take $X^perp$ in $(V^*)^n$ and define $r^∨ (X^perp,Y^perp)=r(Y,X)$. Extension of linear forms separates a vector outside any subspace, so order is exactly reversed. Annihilators interchange sums and intersections. For the less immediate direction, a functional vanishing on $X and Y$ gives on $X+Y$ the sum of a functional vanishing on $X$ and one vanishing on $Y$, and the two can be extended with their sum prescribed. For a matrix $A$ we have
  $ (A X)^perp=(A^t)^(-1) X^perp, quad
    (A^(-1) Y)^perp=A^t Y^perp. $
  For the second identity a functional vanishing on the inverse image factors through the image modulo $Y$, and extends to the whole quotient. This proves closure and the dual image rule. The symmetric distance is unchanged. Thus using $K(x,-c)^perp$ for sources and $S(x,-c)^perp$ for targets gives the transposed numerical ranks. The scalar exponent $c-f+norm(xi-zeta)^2 slash 2$ is unchanged under exchange and negation of the heights. Convexity and the height rule follow as well.
]

#source[For relative dimensions see project 11, #raw("P/M03434.lean"), especially #raw("w924590") and #raw("w961244"). Compare Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=92")[_An arithmetic system of measured subspaces_], Lemmas 5.3, 5.4 and 5.11. The free-space test here uses all available target conditions as the denominator from the start. It proves the two-list realization directly, using the earlier witness theorem.]

#problems[
#exercise([Collapsing a label])[
  Let two input labels be equivalent in the preorder. Show that adding a duplicate with the same output column does not change the rank. Give a proof using the numerical rules and another using subspaces.
]
#exercise([Bottom changes])[
  Let $B'<=B$ be two finite meets of targets. Show that the map between bounded formulas given by adding $B$ preserves sums and contracts directed differences. Find a finite-dimensional example where it does not preserve intersection.
]
]
