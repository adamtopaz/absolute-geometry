#import "style.typ": *
#let Hb=math.op("H₂")
#let Pl=math.op("Pl")

= Heights in coordinates <ch-coordinates>

#intro[How close is the abstract height to the familiar height defined by maximal minors? Over a rational point of a Grassmannian we can answer this question with a uniform bound. The argument also gives an entropy estimate for the sum and intersection of two subspaces, where the index of their integral sum appears with coefficient one.]

== Changing an archimedean box <sec-height-frame>

For a list of coordinate weights $a$ let $B(a)$ be the real box with radii $exp(-a_i)$. We continue to write $s(a)=sum_i a_i$. Use a height constructed by the mean in #xr("global-height").

#prop([Containment of boxes],key:"height-frame")[
  Suppose $g in GL_m (QQ)$ and $g^(-1) B(b) subset.eq B(a)$. Then
  $ h(g S,b)+I(g,S)<=h(S,a)+s(b)-s(a)-log abs(det g). $
  The last three terms after $h(S,a)$ together give the logarithm of $vol(g B(a)) slash vol(B(b))$.
]

#proof[
  A test on $(g S,b)$ with an arbitrary additional summand pulls back by $g^(-1)$ on the indicated rows to an admissible test on $(S,a)$. Indeed the image of its column cube in these rows belongs to $B(b)$, and the pulled-back image belongs to $B(a)$. The change in $Delta$ is $-log abs(det g)+I(g,S)$ by #xr("direction-frame") and the chain rule on inverse maps. The weight sum changes by $s(a)-s(b)$. This gives the claimed inequality first for $Psi$ with the same additional summand. Apply it to repeated copies to obtain the contextual inequality for $Phi$, subtract $Phi$ of the extra summand and average. Finally $vol(B(a))=2^m exp(-s(a))$.
]

#prop([Height of a graph],key:"height-graph")[
  For a rational matrix $g$ let $f x=(x,g x)$ and $G=f S$. Then
  $ h(G,(a,b))+I(f,S)<=h(S,a)+L(g;a,b). $
]

#proof[
  Start with an arbitrary test on $G$ with an additional summand, before applying any projection. Pull back by $(x,y) |-> (x,y-g x)$ as in #xr("weighted-ops"). The change in $Delta$ is $I(f,S)$, and the new zero coordinates can be made auxiliary with the loss $L(g;a,b)$. This is the bound for $Psi$ with the extra summand. Repeat and average as in #xr("height-frame").
]

The graph inequality followed by the projection inequality gives the general matrix estimate in #xr("global-height"). Using both separately permits a choice of which coordinates to keep as parameters.

== A rational Grassmannian <sec-grassmann>

Let $V subset.eq QQ^m$ have dimension $d>0$ and let $B$ be an integer matrix whose columns form a basis of $V sect ZZ^m$. For a $d$-element row set $I$ write $B_I$ for the corresponding square matrix, with rows in increasing order. The maximal minors have greatest common divisor one, since the image is saturated. Define
$ H_Pl (V,a)=max_(I:det B_I!=0)
   (log abs(det B_I)+s(a_I)). $
This is independent of the basis by unimodularity. At zero weights it is the ordinary logarithmic projective height of the point in Plücker coordinates. The corresponding subspace of the rank lattice is $S=B W^d$.

#thm([Comparison with the Plücker height],key:"plucker")[
  For every list of real weights $a$,
  $ H_Pl (V,a)<=h(S,a)<=H_Pl (V,a)+(m-d)log(1+d). $
]

#proof[
  The elementary divisors of $B$ are all units, so $I(B,W^d)=0$. If $det B_I!=0$, projection $pi_I$ to those rows is injective on $S$ with image $W^d$. The chain rule gives $I(pi_I,S)=log abs(det B_I)$. Use the coordinate projection inequality of #xr("global-height") and $h(W^d,a_I)=s(a_I)$. This proves the lower bound for each such $I$.

  Take $I$ attaining the maximum and write $J$ for the complementary row set. After permuting coordinates, $S$ is the graph of $g=B_J B_I^(-1)$ on $W^d$. Its graph embedding $f$ has index $-log abs(det B_I)$, by composing with $B_I$ to recover $B$. For row $j in J$ and column indexed by $i in I$, Cramer's rule expresses $abs(g_(j i))$ as the ratio of the absolute minor with row $i$ replaced by $j$ to the chosen absolute minor. Maximality gives
  $ abs(g_(j i))exp(a_j-a_i)<=1. $
  Thus $L(g;a_I,a_J)<=(m-d)log(1+d)$. Apply #xr("height-graph").
]

#ex([Two homogeneous coordinates])[
  For a nonzero pair $(u,v)$ of relatively prime integers let $S$ be the line it generates. With zero weights the preceding argument actually gives
  $ log max(abs(u),abs(v))<=h(S)<=log(abs(u)+abs(v)). $
  For example, if $abs(u)>=abs(v)$, use the graph of multiplication by $v slash u$ with cost $log(1+abs(v slash u))$. This makes the comparison with the height in #xr("ch-heights") explicit.
]

#prop([Unbounded height near zero],key:"height-not-continuous")[
  In two coordinates there are finite subspaces $S_i$ of positive ranks tending to zero whose heights tend to infinity.
]

#proof[
  On one nonempty block choose generating cuts $U_i$ of ranks $1 slash i$ for $i>=2$ by the Gaussian law. Let $S_i$ be the graph of multiplication by $q_i=2^(i^2)$ on $U_i$. Projection to the first coordinate shows $r(S_i)=1 slash i$. Projection to the second has image $U_i$ and index $r(U_i)log q_i$ by #xr("index-multiplier") and the integral graph calculation. The height is therefore at least $h(U_i)+i log 2$. Since $h(U_i)>=0$, this proves the claim.
]

This example takes place on a single sample. The problem with completion already occurs in the coefficients of one rational graph.

== The cost of a sum and an intersection <sec-height-sum>

For two finite unary subspaces $U,V$ put
$ J(U,V)=I((1,1),U ⊕ V)
   =sum_p log p dot iota(P_p (U)+P_p (V)). $
Here $J(U,V)$ is the index of a sum, with subspaces as arguments. Write $u=r(U)$, $v=r(V)$ and $w=r(U+V)$.

#thm([An entropy inequality for two subspaces],key:"height-sum")[
  Suppose $u>=v$. Then
  $ h(U+V)+h(U sect V)+J(U,V)
     <=h(U)+h(V)+(1-u) Hb(frac(w-u,1-u)), $
  with error zero for $u=1$. In particular the error is at most $log 2$. It vanishes when either subspace contains the other or when the sum is the whole space.
]

#proof[
  Use the integral change $g(x,y)=(x+y,y)$ on $U ⊕ V$. Its index and logarithmic determinant vanish. Give its output weights $(b,c)$. The inverse sends this box into the box with weights $(a,c)$ for
  $ a=-log(exp(-b)+exp(-c)). $
  Projection to the first output has image $U+V$, coordinate kernel $U sect V$ and index $J(U,V)$. For the index, compose with $g$ and use the chain rule, since $g$ has index zero on every subspace. Combining #xr("height-frame") with #xr("global-height") and using the unary shift formulas gives
  $ &h(U+V)+h(U sect V)+J(U,V) \
     &quad <= h(U)+h(V)+(1-w)b+(w-u)c-(1-u)a. $
  The two coefficients $1-w,w-u$ are nonnegative and add to $1-u$. For $u<1$ choose $exp(-b)$ and $exp(-c)$ in the ratio $(1-w):(w-u)$. The error becomes the stated entropy. When one coefficient vanishes take a limit. For $u=1$ the error is already zero. The uniform bound follows from $Hb<=log 2$.
]

#cor([The full-rank case],key:"height-complements")[
  If $U+V=W$, then
  $ h(U sect V)+J(U,V)<=h(U)+h(V). $
  Thus for complementary rational subspaces the total defect of integral complementarity is bounded by the sum of their heights.
]

#proof[
  Apply #xr("height-sum") and use $h(W)=0$.
]

#problems[
#exercise([Weighted lines])[
  Derive the two-coordinate estimate for arbitrary weights by replacing $abs(u),abs(v)$ in both bounds by $abs(u) exp(a_1),abs(v) exp(a_2)$.
]

#exercise([A repeated primitive vector])[
  For a primitive nonzero $z in ZZ^m$ and any finite unary subspace $U$, show
  $ h(z U)>=h(U)+r(U)log max_i abs(z_i). $
  Give an upper bound by writing the image as a graph over one coordinate.
]

#exercise([The better orientation])[
  Perform the proof of #xr("height-sum") after interchanging $U,V$. For fixed $w$, show that using the larger of $u,v$ as the first rank gives the smaller bound.
]
]
