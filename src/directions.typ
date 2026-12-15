#import "style.typ": *
#let Hb=math.op("H₂")
#let rel=math.op("rel")

= Rational directions and weighted subspaces <ch-directions>

#intro[There is a more flexible way to perform the elimination of #xr("ch-pivots"). Instead of deleting a coordinate we add a direction to the current subspace. A direction can be specified by rational coordinates. Clearing a denominator then has a price, and its coefficient is exactly the new rank contributed by that direction.]

== Adding one direction <sec-one-direction>

For a finite rational subspace $S subset.eq W^m$ and a column $v in QQ^m$ put
$ S'=S+v W, quad d(S,v)=r(S')-r(S). $
For integral $v$ let $A_v (x,z)=x+v z$ and define
$ j(S,v)=I(A_v,S ⊕ W). $
The symbol $j$ in this chapter measures the index of a single added direction. Its local contribution is the length of $P_p (S')$ over $P_p (S)+v O$. In particular it is zero if $v W<=S$.

#lem([Scaling a direction],key:"direction-scale")[
  For $q in ZZ$ nonzero and $v$ integral,
  $ j(S,q v)=j(S,v)+d(S,v) log abs(q). $
]

#proof[
  Put $B(x,z)=(x,q z)$, so $A_v B=A_(q v)$. The restriction of $B$ to $S ⊕ W$ has index $log abs(q)$ with image the same rational subspace. Let
  $ U=braces(z:v z in S). $
  Rank-nullity for $A_v$ gives $r(U)=1-d(S,v)$. On the kernel of the composite, $B$ maps $(-q v z,z)$ to $(-v(q z),q z)$ for $z in U$. Both graph embeddings have index zero, as seen by projecting to the last coordinate. Thus the index of $B$ on the kernel is $r(U)log abs(q)$. Apply #xr("index-chain") and subtract.
]

For a rational column set
$ j(S,v)=j(S,q v)-d(S,v)log q $
using any positive integer clearing its denominators. By the lemma this is independent of the choice and scales by $d(S,v)log abs(c)$ under multiplication of $v$ by any $c in QQ^times$. This operation homogenizes the *direction*. For a rational column the result need not be the ordinary rational index of the matrix $A_v$.

For an ordered list $V=(v_1,dots,v_l)$ let $T_0=S$, $T_i=T_(i-1)+v_i W$ and put
$ Delta(S;V)=sum_i j(T_(i-1),v_i). $
A list is *complete for $S$* if $T_l=W^m$. It may contain dependent directions. The triangular list used in #xr("pivot-entropy") is an example, for which $Delta$ is the sum of the projection indices in the elimination.

== A change of all coordinates <sec-directions-frame>

#thm([Change of frame],key:"direction-frame")[
  For $g in GL_m (QQ)$ and a complete list one has
  $ Delta(g S;g V)=Delta(S;V)+log abs(det g)-I(g,S). $
  For a partial list replace $log abs(det g)$ by $I(g,T_l)$.
]

#proof[
  First take $g$ and one column $v$ integral. Compute the index on $S ⊕ W$ of
  $ g A_v=A_(g v) (g ⊕ Id). $
  Factoring on the left gives $j(S,v)+I(g,S')$. Indeed the composite has the kernel of $A_v$, and the latter map has zero index on its own kernel. Factoring on the right gives $I(g,S)+j(g S,g v)$. On the kernel the change of the first coordinates takes $(-v z,z)$ to $(-g v z,z)$, an identification of two integral graphs of index zero. This proves
  $ j(g S,g v)-j(S,v)=I(g,S')-I(g,S). $
  For rational $v$ clear its denominators. The two direction corrections cancel because $g$ preserves the rank increment. For rational $g$ replace it by $q g$ integral. The extra term on the left is $d(S,v)log q$, and that on the right is $(r(S')-r(S))log q$. This proves the identity in general.

  Summing over the list telescopes. For a complete list use #xr("index-rational") on the whole space.
]

#ex([A warning about denominators])[
  In two coordinates take $S=W ⊕ 0$ and $v=(1 slash 2,1)$ written as a column. The direction adds rank one, and $j(S,(1,2))=log 2$ by the determinant formula on the two free coordinates. Hence $j(S,v)=0$. To see an actual difference from the rational matrix index take instead $S=W$ in one coordinate and $v=1 slash 2$. Now $d=0$ and $j=0$. But $I((1,1 slash 2), W^2)=-log 2$, because clearing the whole row gives the primitive row $(2,1)$.
]

== Gluing two lists <sec-glue-lists>

Use two groups of coordinates $x,y$, and put $Q=pi S$, $K=braces(y:(0,y) in S)$ as in #xr("sec-two-groups"). Take a complete list $V$ for $K$ in the $y$-space and a complete list $U$ for $Q$ in the $x$-space. Write $V;U$ for the list obtained by first inserting the columns of $V$ in the $y$-coordinates and then those of $U$ in the $x$-coordinates, with zeros in the other group.

#prop([Projection formula for directions],key:"glue-lists")[
  The list $V;U$ is complete for $S$, and
  $ Delta(S;V;U)=I(pi,S)+Delta(K;V)+Delta(Q;U). $
]

#proof[
  First assume the columns are integral. At a step acting in the $y$-coordinates the projection to $x$ remains $Q$. Its kernel gains precisely the prescribed column in the $y$-space. With $T$ the space before the step and $T'$ after it, write $K_T$ for the current kernel. We have
  $ j(T,(0,v))+I(pi,T')=I(pi,T)+j(K_T,v). $
  In fact apply #xr("index-kernel") to $T ⊕ W$, grouping the extra coordinate with $y$ and using $H(y,z)=y+v z$. Projection with an extra free coordinate has the initial projection index since the extra coordinate is killed. The formula extends to rational $v$ because the added ranks in the two spaces agree.

  Sum over $V$. At its end the entire $y$-space belongs to the current subspace. That subspace is therefore $Q ⊕ W^n$ and has projection index zero. The remaining steps give exactly $Delta(Q;U)$ by direct sums.
]

#cor([A flag of coordinate projections],key:"glue-chain")[
  Partition the ambient coordinates into ordered groups. Project away each group successively. For each step take any complete list on the coordinate kernel of that projection in the current subspace. Place these lists in their respective coordinates in order. Their combined index $Delta$ is the sum of their individual indices plus all the successive projection indices.
]

#proof[
  Iterate #xr("glue-lists"), including the last projection onto the empty group. Its index is zero.
]

The columns chosen in a group may mix its coordinates arbitrarily. We will use groups meeting two different copies of the original subspace.

== An entropy bound with arbitrary denominators <sec-rational-row>

For a rational matrix $V$ write $R_k (V)=sum_i abs(v_(k i))$. Given a real list $a$ of coordinate weights, call an ordered list of columns admissible if
$ R_k (V)<=exp(-a_k) quad "for every row" k. $
This is exactly the assertion that the matrix maps the real unit cube into the box with radii $exp(-a_k)$.

#thm([The rational box estimate],key:"rational-box")[
  For a box $D=⨁_k U_k$ of generating cuts and a complete admissible list,
  $ Delta(D;V)+sum_k a_k<=H(D,a). $
]

#proof[
  Choose positive integers $q_i$ clearing the individual columns and apply #xr("ordered-index") to the columns $q_i v_i$ in order. The index sum is $Delta(D;V)+sum_i d_i log q_i$, where $d_i$ is the added rank at step $i$. The row law assigns total mass $d_i$ to the new column $i$. Hence the term $sum_i d_i log q_i$ occurs also on the right and cancels.

  As in #xr("pivot-entropy"), each row puts mass $r_k=r(U_k)$ on its initial standard column. Conditional on the remaining mass, the logarithmic sum inequality bounds its other contribution, including the splitting entropy, by
  $ Hb(r_k)+(1-r_k)log R_k (V)
      <=Hb(r_k)-(1-r_k)a_k. $
  If $R_k (V)=0$ the row law forces $r_k=1$, and the conditional term is omitted. Sum and rearrange to obtain the claim.
]

#rem([Why real weights are useful])[
  The bound involves no choice of a common denominator and permits arbitrarily small positive row radii. Under a diagonal rational change of coordinates, the row radii can be changed exactly by the corresponding absolute values. The determinant term in #xr("direction-frame") will cancel the sum of the changes in their logarithms.
]

#problems[
#exercise([One-column correction])[
  For a rational $v$ express $j(S,v)-I(A_v,S ⊕ W)$ in terms of the rational graph embedding $z |-> (-v z,z)$ on $U=braces(z:v z in S)$. Check the sign on the one-dimensional example above.
]

#exercise([Ordinary subspaces])[
  For a rational subspace of $QQ^m$ use a basis of its saturated integral lattice. If exactly $m-dimm S$ independent directions complete it to the whole space, express $Delta(S;V)$ using a determinant. What changes when the directions are dependent modulo $S$?
]

#exercise([The triangular case])[
  Recover #xr("pivot-entropy") from #xr("rational-box") by scaling the columns by rational numbers approaching $exp(-a_i)$ and the row radii by the factors $exp(L_k)$. Include the correction to the weights of the initial cuts.
]
]
