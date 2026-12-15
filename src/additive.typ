#import "style.typ": *
#let Hb=math.op("H₂")

= An additive arithmetic degree <ch-additive>

#intro[The extremum over rational directions is superadditive. A global height should be additive on direct sums. We will average the change of the extremum on adjoining one fixed subspace to a varying one. The inequalities of the last chapter hold in every additional summand, so they survive the averaging.]

== Bounded changes <sec-bounded-changes>

Let $cal(M)$ be the commutative monoid of weighted finite subspaces up to permutations carrying the subspace and the weights together. Its operation is direct sum. This is a set, since the questions use finite lists of labels and the coordinates can be numbered. For $X in cal(M)$ form the function
$ D_X (Z)=Phi(X ⊕ Z)-Phi(Z) quad (Z in cal(M)). $

#lem([Uniform bounds],key:"bounded-difference")[
  For each fixed $X$, the function $D_X$ is bounded. In particular for $X=(S,0)$, $S=M(D sect kerop N)$ with an integral presentation and $A=mat(Id;N;M)$,
  $ 0<=D_X (Z)<=H(D)+L(A;0,0) $
  for every $Z$. For a box $X=(D,b)$ one has $D_X (Z)<=H(D,b)$.
]

#proof[
  Superadditivity gives $D_X (Z)>=Phi(X)$, which is nonnegative at zero weights. The upper bound for a box follows from #xr("weighted-elementary") and #xr("repeated-limit"). Apply #xr("contextual") to $A$ with zero weights, leaving $Z$ in place. The kernel is zero and has nonnegative extremum. Thus
  $ Phi((A D,0) ⊕ Z)<=Phi((D,0) ⊕ Z)+L(A;0,0). $
  Apply the projection inequality with the same extra summand, first keeping the kernel of projection to the $N$-rows and then the image under projection to the $M$-rows. In both steps the unused subspace has zero weights, hence can be dropped from the right hand side by superadditivity. This gives the desired bound after subtracting $Phi(Z)$. Finally the estimate after #xr("weighted-finite") holds also for $Phi$, by applying it to direct powers. It bounds the change in $D_X$ under any fixed change of the weights, independently of $Z$.
]

We will use the cocycle identity
$ D_(X ⊕ Y) (Z)=D_X (Y ⊕ Z)+D_Y (Z). $
It follows by inserting the same term twice with opposite signs. This is the reason for averaging the *change*.

== Translation-invariant averages <sec-mean>

#lem([A simultaneous average],key:"weighted-mean")[
  There exists a positive real linear functional $M$ on all bounded real functions on $cal(M)$ which takes the value one on the constant function one, is invariant under all translations $Z |-> Z ⊕ X$, and is invariant under the action of the group $G$ of finite block permutations of the sample.
]

#proof[
  For a finite list $X_1,dots,X_l$ average a bounded function over the multiset
  $ X_1^(n_1) ⊕ dots ⊕ X_l^(n_l), quad 0<=n_i<N, $
  with uniform weights on the $N^l$ tuples. Collisions in the monoid have no effect on this prescription. Translation by $X_i$ changes the average of $f$ by at most $2 norm(f)_infinity slash N$, since only the two end faces remain after cancellation.

  Direct the finite lists, viewed as finite subsets, by inclusion, and let $N$ tend to infinity. Every average belongs to the product of the intervals $[-norm(f)_infinity,norm(f)_infinity]$ indexed by bounded functions $f$. Compactness gives a convergent subnet in this product. The limit is positive, linear, normalized and invariant under all the translations.

  Each finite subgroup of $G$ can now be used to average the translates of this functional. These remain invariant under every monoid translation, since the group acts by monoid automorphisms. Every finite set of elements of $G$ is contained in a single finite group of permutations on a sufficiently large block. Take a limit along the increasing family of block groups using the same compactness argument. This gives the required simultaneous invariance.
]

#thm([Global height],key:"global-height")[
  The arithmetic comparison data admit a real height $h(S,a)$ on weighted finite rational subspaces satisfying all the following properties.

  + The height is additive on direct sums and invariant under coordinate permutations with their weights and under the sample group. At weights zero it is nonnegative. For every box of generating cuts $h(D,b)<=H(D,b)$.
  + For a diagonal rational change $d$ with nonzero entries, writing $c_i=log abs(d_i)$, and for every $t in RR$,
    $ h(d S,a-c)&=h(S,a)-I(d,S), \
      h(S,a+t)&=h(S,a)+t r(S). $
    The height is continuous in the weights.
  + For a coordinate projection as in #xr("weighted-ops"),
    $ h(K,a_y)+h(Q,a_x)+I(pi,S)<=h(S,a). $
  + For every rectangular rational matrix $g$ and arbitrary weights $a,b$,
    $ h(S sect kerop g,a)+h(g S,b)+I(g,S)
         <=h(S,a)+L(g;a,b). $
]

#proof[
  Put $h(X)=M(D_X)$ using #xr("bounded-difference") and #xr("weighted-mean"). Translation invariance and the cocycle identity give additivity. For $g in G$ one has $D_(g X) (g Z)=D_X (Z)$ by invariance of the extremum, which gives invariance of $h$. The box and sign bounds follow by positivity of the average. The equalities and uniform continuity estimate in the weights hold for the differences by #xr("weighted-units") and #xr("repeated-limit"), so hold for their averages.

  Subtract $Phi(Z)$ in each line of #xr("contextual"). This gives the same inequalities for the functions $D$ with the two pieces *together* on the right. Take averages and then use additivity of $h$ to separate the two pieces. This proves the last two assertions.
]

The construction makes a choice of a mean. There is no uniqueness assertion. Every height obtained this way satisfies the same inequalities. In particular
$ h(0,a)=0, quad h(W^m,a)=s(a) $
by the unary box bounds at zero, the common shift formula and additivity.

== Optimizing the scale <sec-weighted-capacity>

For a nonnegative list $R=(R_1,dots,R_n)$ let $s$ be the number of positive entries. When $0<=r<=s$ put
$ C(R,r)=inf_(lambda>0)
  (r log lambda+sum_j log(1+R_j slash lambda)). $
We will use $R_j=R_j (g)=sum_i abs(g_(j i))$. Then $r(g S)<=s$ because the zero rows do not contribute. Write $h(S)=h(S,0)$.

#prop([The row bound],key:"height-capacity")[
  One has
  $ h(S sect kerop g)+h(g S)+I(g,S)
     <=h(S)+C(R(g),r(g S)). $
  Furthermore
  $ C(R,r)=max_t sum_(j:R_j>0) (Hb(t_j)+t_j log R_j), $
  where $0<=t_j<=1$, $t_j=0$ for $R_j=0$ and $sum_j t_j=r$.
]

#proof[
  In #xr("global-height") take source weights zero and common target weight $-log lambda$. Moving its effect on the image height to the other side gives the asserted bound for each $lambda$.

  For any feasible $t$ the two-term logarithmic sum inequality gives
  $ Hb(t_j)+t_j log(R_j slash lambda)<=log(1+R_j slash lambda) $
  on each positive row. Sum and use the constraint. For $0<r<s$ choose the unique positive $lambda$ with
  $ sum_(j:R_j>0) frac(R_j,lambda+R_j)=r. $
  Such a number exists by strict monotonicity and the endpoint limits. Taking the displayed summands as the $t_j$ gives equality. For $r=0$ take $lambda$ to infinity. For $r=s$ take it to zero. These give respectively zero and $sum_(j:R_j>0) log R_j$, including the empty list case.
]

For $R_j=1$ on every row this cost is $n Hb(r slash n)$ when $n>0$. A coordinate projection satisfies the stronger third inequality of #xr("global-height"), which has no extra cost at all. The improvement comes from separating coordinates already present, with no need to enlarge the target box.

== Comparison with the arithmetic degree <sec-source-height>

#defn([Global degree],key:"height-degree")[
  For a finite subspace put $ardeg(S)=-h(S)$. For an integer matrix $g$ set
  $ B_g=max(1,max_(j,i) abs(g_(j i))), quad
    sigma(g)=sum_j log(1+card braces(i:g_(j i)!=0)), $
  using $B_g=1$ for an empty matrix.
]

#cor([Degree inequalities],key:"height-source")[
  Degree is additive, invariant under the two permutation actions and nonpositive. For each generating cut $U$,
  $ -Hb(r(U))<=ardeg(U)<=0. $
  For $g$ an integer matrix injective on $S$,
  $ ardeg(g S)>=ardeg(S)+I(g,S)-r(S)log B_g-sigma(g). $
  For coordinate projection with coordinate kernel $K$ and image $Q$,
  $ ardeg(K)+ardeg(Q)>=ardeg(S)+I(pi,S). $
]

#proof[
  These are the sign changes in #xr("global-height") and #xr("height-capacity"). In the injection case take $lambda=B_g$ in the infimum and use $R_j (g) slash B_g<=card braces(i:g_(j i)!=0)$. The image rank is $r(S)$ by injectivity.
]

#source[The structure #raw("M33392.v622112") of project 11 asks for these assertions when the integer matrix is injective on the full ambient space, and allows the additional loss $m log 2$ on projecting from $m$ coordinates. Summability is #xr("finite-height"). If a total function is desired one can set the degree to zero off the finite questions, since the laws of that structure apply only to finite questions. The existence theorem is #raw("M55384.w378748"), using #raw("M65603.w079990"), #raw("M30786.w033497.v700095") and the estimate #raw("M56691.w802280"). Here the simultaneous inequalities come from averaging bounded differences after #xr("contextual").]

#rem([Limits of subspaces])[
  We have continuity in the finitely many *weights* on a fixed subspace. Neither the theorem nor the definition extends the degree by continuity in the rank metric. The phenomenon of #xr("slow-reduction") gives a warning. In fact the projection inequality itself will force discontinuity of the height.
]

#problems[
#exercise([The finite mean estimate])[
  Given $k$ bounded changes $D_X$ and finitely many translations, give an explicit finite multiset on which all their averages are invariant under the given translations up to $eps$. Include a prescribed finite group of sample permutations.
]

#exercise([Optimizing a diagonal map])[
  For a square diagonal integer matrix with nonzero diagonal, compare the optimized row cost with the determinant on the whole space. Give examples with strict slack on a proper coordinate subspace.
]

#exercise([A block matrix])[
  Show $C((R,R'),r+r')>=C(R,r)+C(R',r')$ for lists concatenated on the left. Give the equality condition when both separate minimizers are positive and finite. Explain why applying two separate height inequalities can be better than using one block diagonal matrix.
]
]
