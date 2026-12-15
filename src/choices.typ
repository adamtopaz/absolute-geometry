#import "style.typ": *

= What lies below the integers? <ch-choices>

#intro[Suppose that we could form a surface with two independent copies of the arithmetic line. What would a point of this surface be? Even before defining the surface, we can prove that ordinary test schemes would all land on its diagonal. This observation dictates our first construction.]

== The problem of two structures <sec-two>

Write $XZ = Spec ZZ$. Every scheme has a unique map to $XZ$. A functor $iota$ from schemes to a category with finite limits should preserve the fiber product $X times_S Y$ whenever $S$ is a scheme. At the same time, we want a terminal object $Abs$ in the new category and a product
$ Sq = iota XZ times_Abs iota XZ $
in which the diagonal is proper as a subobject. The word _absolute_ will refer to the base $Abs$. We often write $XZ$ for its image when the category is clear.

#prop([The obstruction from ordinary points],key:"ordinary-obstruction")[
  If $iota$ is fully faithful, each map $iota U arrow.r Sq$ factors uniquely through the diagonal. In particular, if the objects $iota U$ form a generating family, the diagonal is an isomorphism.
]

#proof[
  Both projections of such a map belong to the singleton $Hom(U,XZ)$. The two projections of $Sq$ therefore agree after precomposition by every member of the family. If the family generates, they agree. Either projection is then inverse to the diagonal.
]

So we need new tests. The problem is analogous to asking for maps out of dual numbers when studying a tangent space. Here even the number of ways to interpret an integer must be allowed to vary.

An integer has several roles. It acts as a scalar on an additive group, it belongs to a multiplicative monoid, and it can count a finite collection of alternatives. We shall use all three. Our first coordinates are choices of weights, with the operation of making a second choice conditional on the first. The restriction to choices of total weight one remembers addition, whereas multiplication along branches can be studied separately.

== Experiments and substitution <sec-markov>

We recall the little probability theory needed to start. In a Markov category each object carries compatible copying and discarding maps $Delta_X:X arrow.r X otimes X$ and $!_X:X arrow.r I$. They make each object a commutative comonoid, the tensor product carries the product comonoid, and discard is natural. A state is an arrow $I arrow.r X$.

#defn([Deterministic arrow],key:"deterministic")[
  A channel $f:X arrow.r Y$ is deterministic when
  $ Delta_Y f=(f otimes f)Delta_X. $
  A random variable on a state $p:I arrow.r Omega$ is here a deterministic arrow $X:Omega arrow.r A$ together with the specified sample state. Its law is $X p$. The joint law of $X,Y$ is $(X otimes Y) Delta_Omega p$.
]

In finite sets with rational stochastic matrices, composition is matrix multiplication in the appropriate order. Copying sends $x$ to $(x,x)$. In a row $(a_i)$ of a deterministic matrix the displayed identity says $a_i^2=a_i$ and $a_i a_j=0$ for $i!=j$. Exactly one entry is one and the others vanish. We recover a function of the sample. Applying a fair coin channel twice independently instead of copying its outcome gives different laws. For example, in the first procedure the two outcomes disagree with probability $1 slash 2$.

For the next construction we need the tree of choices, including its leaves. A distribution $(a_1,dots,a_m)$ followed on branch $i$ by a distribution $(b_(i 1),dots,b_(i n_i))$ gives the distribution $(a_i b_(i j))_(i,j)$ on the disjoint union of the leaf sets. Identifying leaves with the same name is another operation. We will give that operation a role later, when the questions concern which events are observable. Requiring it at this stage would identify the cost of any distribution with the cost of a singleton after all leaves are merged.

#ex([Grouping six tickets],key:"six")[
  First choose a group of size $1,2$ or $3$ with probabilities $1 slash 6,1 slash 3,1 slash 2$, respectively. Then choose uniformly in that group. The composite is uniform on six tickets. If the cost of a uniform sample of $n$ points is $log n$, the chain rule assigns the group choice cost
  $ log 6 - 1/3 log 2 - 1/2 log 3. $
  Later the same calculation will produce a divisor with rational coefficients before any logarithm is taken.
]

== Weighted operations over a ring <sec-operad>

All rings in this book are commutative with identity, and ring maps preserve the identity. The zero ring is allowed. For $n>=1$ set
$ P_A (n)= braces((a_1,dots,a_n) in A^n : sum_i a_i=1). $
An element of $P_A (n)$ is called an $n$-ary choice. The entries need satisfy only the displayed equation. For instance $(2,-1)$ is a choice over $ZZ$.

We use symmetric operads in sets, with one color and only positive arities. Such an operad $T$ consists of sets $T(n)$ with permutation actions, a unary identity and substitution maps
$ T(m) times product_(i=1)^m T(n_i) arrow.r T(sum_i n_i). $
We write $t(s_1,dots,s_m)$ for the value. Substitution is associative, unital, and equivariant under relabeling branches and leaves. In particular a tree has a value independent of the order in which one performs intermediate substitutions.

#defn([Interchange],key:"interchange")[
  For $t in T(m)$ and $s in T(n)$ we require the two composites $t(s,dots,s)$ and $s(t,dots,t)$ to agree after transposing the $m times n$ array of leaves. Let $D(n)=braces(1,dots,n)$, with substitution selecting the indicated leaf in the indicated branch. We use operads equipped with a map $D arrow.r T$ and satisfying interchange. Denote their category by $Op$ and the chosen selectors by $e_i$.
]

The tree rule above defines $P_A$ in $Op$. Interchange expresses $a_i b_j=b_j a_i$, and $e_i$ has its only nonzero entry at $i$ when $A$ is nonzero. We also need a version before imposing total mass one. If $M$ is a commutative monoid with absorbing zero and identity, let $Wop(M)(n)=M^n$ with the same substitution. For a ring $A$, write $A^bullet$ for its multiplicative monoid, with zero included. Then $P_A$ is a suboperad of $Wop(A^bullet)$.

#thm([Reconstruction of addition],key:"ring-operad")[
  Applying a unital ring homomorphism to the entries gives a bijection
  $ Hom_Ring (A,B) arrow.r Hom_Op (P_A,P_B). $
]

#proof[
  Let $F:P_A arrow.r P_B$. Put $t=(1,1,-1)$ and write $F(t)=(c,c,d)$ by symmetry. In the tuple $t(t,1,1)=(1,1,-1,1,-1)$ equal entries can be interchanged, so their images coincide. Comparing entries one and four and then three and five gives
  $ c^2=c, quad c d=d, quad 2c+d=1. $
  Multiply the last identity by $c$. Its left side is unchanged, so $c=1$ and $d=-1$.

  For any two choices $a,b$ the tuple $t(a,b,1)$ places them side by side and appends $-1$. Its image does the same to $F(a),F(b)$. Interchanging two equal entries across the two blocks proves that an entry has the same image wherever it occurs. Every $x$ occurs in $(x,1-x)$, so $F$ acts entry by entry by a function $f:A arrow.r B$.

  Selectors give $f(0)=0$ and $f(1)=1$. Substitution gives $f(x y)=f(x)f(y)$. Comparing the total masses of the images of $(x,y,1-x-y)$ and $(x+y,1-x-y)$ gives $f(x+y)=f(x)+f(y)$. Conversely, each ring map has the required properties.
]

The negative weight in $(1,1,-1)$ played a precise role. It allowed us to compare two unrelated lists without rescaling either one. This is one place where passing from probabilities to signed choices changes the algebra.
== Tests with several rings <sec-tests>

A point of the absolute square should choose two interpretations of integer choices. A point of the ordinary affine plane must still be determined by its two coordinates over one interpretation. We organize tests to meet both requirements.

#defn([Marks and entries],key:"marks")[
  A marked operad consists of $T in Op$ and a set $S_T$ of embeddings $lambda_s:P_(R_s) arrow.r.hook T$. Each embedding is injective in every arity. Its restriction along $P_ZZ arrow.r P_(R_s)$ is its _integer interpretation_. These interpretations must be pairwise distinct. A morphism of marked operads carries each marked suboperad into a marked suboperad.
]

The target of a mark under a morphism is unique. Indeed the composite on integer choices already determines that target by #xr("ring-operad"). On each mark the morphism induces a ring map. The embedding of a marked ring into a test will also supply a way of reading its entries alongside those of other rings. We give the construction explicitly.

#defn([Coefficient monoid],key:"monoid")[
  Let $M(T)$ be the commutative monoid with zero generated by a symbol $[t,i]$ for each operation $t$ and input $i$. Impose the following relations.
  + Relabeling relabels the index. The identity has entry one. The entries of $e_i$ are one at $i$ and zero elsewhere.
  + If $u=t(b_1,dots,b_m)$, then $[u,(i,j)]=[t,i][b_i,j]$.
  + On a mark $s$, the symbol $[lambda_s (a),i]$ depends only on $a_i$. Write it as $[a_i]_s$.
]

The resulting maps $R_s^bullet arrow.r M(T)$ are multiplicative by substitution into binary choices, and preserve zero and one. The construction is functorial. Equivalently $T arrow.r Wop(M(T))$ is the universal map to raw weights which reads every mark entry by entry. This description uses no addition between different marks.

#defn([The category of tests],key:"tests")[
  Write $C$ for the full subcategory of marked operads for which each map $R_s^bullet arrow.r M(T)$ is injective and reflects units. The latter condition means $[a]_s in M(T)^times$ implies $a in R_s^times$. We call its objects tests. In particular $D$ with no marks is initial. We give $P_A$ its identity mark, so $M(P_A)=A^bullet$.
]

It suffices to exhibit a single raw reading with these two properties. It factors through $M(T)$, and a unit remains a unit under every monoid map. The two conditions will respectively let us read equations on one mark and restrict comparisons to open subsets.

#prop([Points before descent],key:"marked-points")[
  For a ring $A$ and a test $T$ there is a natural bijection
  $ Hom_C (P_A,T) = ⨿_(s in S_T) Hom_Ring (A,R_s). $
  In particular $Hom_C (P_ZZ,T)=S_T$.
]

#proof[
  A map has one source mark. Its factorization through the chosen target mark is unique because that mark is an embedding. Apply #xr("ring-operad").
]

=== Why the marks matter

Dropping the marks and taking arbitrary operad maps would change the relative affine plane. To see the difficulty, we need a useful family of tests.

#defn([Adding a cost],key:"cost-op")[
  For an $A$-module $V$ let $T(A,V)(n)=P_A (n) times V$. A permutation changes only the tuple. Give selectors and the identity zero cost, and set
  $ (a,u)((b_i,v_i)_i)=((a_i b_(i j))_(i,j), u+sum_i a_i v_i). $
  A _cost rule_ is a permutation-invariant function $E$ on choices, zero on selectors, with
  $ E(a(b_1,dots,b_m)) = E(a)+sum_i a_i E(b_i). $
]

Associativity follows by expanding the weighted sum. Interchange holds because a choice of total mass one followed by an independent choice adds their two costs in either order. A section $P_A arrow.r T(A,V)$ is precisely the graph of a cost rule. Choose any collection of these graphs distinguished on the integers. This gives a test, since forgetting costs reads every marked ring faithfully and reflects units.

If $partial:A arrow.r V$ vanishes at zero and satisfies $partial(a b)=a partial(b)+b partial(a)$, then $partial(1)=0$, and
$ E(a)=-sum_i partial(a_i) $
is a cost rule. Expand the right side on a tree and sum first over the leaves in each branch. Additivity of $partial$ would force this cost to vanish.

#ex([A missing coordinate],key:"missing-coordinate")[
  Take $A=ZZ[x,y]$, $V=QQ(x,y)$, and $partial(g)=g v_(x+y)(g)$ for nonzero $g$, zero at zero. The valuation counts the factors $x+y$. The zero rule and the resulting rule agree on both $ZZ[x]$ and $ZZ[y]$, yet differ on $(x+y,1-x-y)$. The polynomial $1-x-y$ has valuation zero. Thus two unrestricted operad maps from $P_A$ agree on both axes of coefficients. Our point convention prevents this ambiguity by requiring an entire coefficient ring to be specified once over a given integer interpretation.
]

== Three tests away from the diagonal <sec-off>

The following constructions will survive the topology of the next chapter. In each case the marked rings are fields. They exhibit three logically different reasons that two interpretations of integer choices may differ.

#ex([Two characteristics],key:"mixed-test")[
  For $p!=q$ form the monoid consisting of an absorbing zero and the group $field_p^times times field_q^times$. Each field embeds multiplicatively using one factor. In the raw tuple operad take the suboperad generated by the two marked images. If $m equiv 1 mod p$ and $m equiv 0 mod q$, then $(m,1-m)$ gives the two different selectors.
]

#ex([Two magnitudes],key:"power-test")[
  For an odd integer $j>1$ take the suboperad of $Wop(QQ^bullet)$ generated by $P_QQ$ and the entrywise $j$-th powers of its choices. Both are marked copies because the power map is injective on $QQ$. Their values at $(2,-1)$ differ. The two lists have different totals in the raw coordinates. Only the first reading is required to sum to one in that ambient ring.
]

#ex([Two costs],key:"real-test")[
  On $T(QQ,RR)$ use the zero rule and the graph given by $partial(a)=a log abs(a)$, with $partial(0)=0$. The costs on $(2,-1)$ differ by $-2 log 2$. On nonnegative rational choices the second cost is Shannon entropy in nats.
]

#lem([Forgetting cost is intrinsic],key:"cost-forget")[
  Suppose $T(A,V)$ has the zero graph among its marks. Its coefficient monoid is canonically $A^bullet$. In particular the two interpretations in #xr("real-test") have identical entries in the universal reading.
]

#proof[
  Compose the zero-cost operation $(1,1,-1)$ with the unary operation $(1,u)$ in its first or its second position. The two results are the same operation, of cost $u$. Comparing the first entries shows that the unary operation has entry one. Putting this unary operation above any tuple of cost zero now shows that cost has no effect on any entry. The zero mark and forgetting costs give inverse monoid maps.
]

== Coproducts of coefficient systems <sec-coprod>

The category $Op$ has coproducts. One uses trees whose vertices are labeled by the given operads, imposing their substitution relations, common selectors, permutation rules and interchange. This construction has the claimed universal property because evaluation of a tree in any target is forced. We now check when the expected markings on such a coproduct are available.

#prop([Several affine factors],key:"marked-coprod")[
  For finitely many nonzero rings $A_1,dots,A_m$, the coproduct of the $P_(A_i)$ in $Op$ has their canonical maps as marks, and is their coproduct in $C$. Its coefficient monoid is the coproduct of the $A_i^bullet$ among commutative monoids with zero.
]

#proof[
  Form the product of the monoids and identify all tuples with at least one zero entry to a single absorbing zero. This gives their coproduct, since the extension of a family of maps must take a tuple to the product of its images. Each factor, inserted with ones in the other positions, embeds and reflects units. The induced map of the operadic coproduct to the raw tuple operad proves that all the proposed marks embed. The assertion about $M$ follows from its universal property.

  It remains to distinguish the integer interpretations. Two factors in the raw monoid meet only at zero and one. The integer $2$ suffices unless both rings have characteristic two. In that case choose a residue field of each and embed them in one perfect field $k$ of characteristic two. Such a field is obtained by choosing a sufficiently large transcendence basis and taking an algebraic closure. On $P_k$ the function
  $ a |-> (sum_(i<j) a_i a_j)^(1 slash 2) $
  is a cost rule. In the sum for a composite, pairs in different branches give the outer sum, and pairs in one branch contribute $a_i^2$ times the inner sum. Inverse Frobenius is additive. The rule has value one on $(1,1,1)$, the reduction of $(1,1,-1)$. The zero graph and this graph therefore distinguish the two maps into their binary coproduct.

To include all other factors, enlarge $T(k,k)$ by one absorbing operation $bot_n$ in each arity. A composite is absorbing if its root is absorbing, or if any branch of nonzero root weight receives an absorbing operation. An absorbing input on a zero branch can be replaced by any selector of the same arity. The result is independent of that choice. This is associative, since a path over a field has nonzero weight exactly when each edge on it does. Interchange holds because each ordinary tuple has at least one nonzero entry.

  Map each additional factor into this larger operad by keeping selectors and sending every other choice to the absorbing operation. This respects substitution. Indeed, summing leaf weights in each branch shows that a composite can be a selector only if the root is a selector, in which case it is a selector precisely when its selected branch is. The distinction between the original two marks thus survives. Finally, extending marked maps by the operadic universal property already respects every proposed mark.
]

#problems[

#exercise([Idempotent probabilities])[
  Replace rational stochastic matrices by row-sum-one matrices over a commutative ring $A$. Describe deterministic arrows by partitions of $Spec A$ into clopen subsets. What happens when $A$ is local?
]

#exercise([Unnormalized choices])[
  Prove that the entries of a map $P_A arrow.r Wop(M)$ need not be obtained by applying one function to each entry. Try assigning every nonselector the all-zero tuple and keeping the selectors. Explain why the last relation in #xr("monoid") is included.
]

#exercise([Selectors and cost])[
  Check that changing a branch of weight zero has no effect on total cost. Prove that if every merging of leaves also preserves cost, every cost is zero.
]

#exercise([Even powers])[
  Suppose two marks of a test read every integer $n$ by elements $[n]_1,[n]_2$ with $[n]_2=[n]_1^j$ for an even $j>0$. Prove that the second ring has $2=0$, and that $2^j=0$ in the first. Explain the parity restriction in #xr("power-test").
]

#source[For Markov categories see #link("https://arxiv.org/abs/1908.07021")[Fritz, _A synthetic approach to Markov kernels_]. For the relation between operadic substitution and entropy see #link("https://arxiv.org/abs/2107.09581")[Bradley, _Entropy as a Topological Operad Derivation_]. The marked tests and the coefficient monoid used here are part of the proposed geometry.]
]
