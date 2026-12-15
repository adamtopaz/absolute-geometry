#import "style.typ": *
#let perim=math.op("per")
#let Hull=math.op("conv")

= The perimeter of a common choice <ch-perimeter>

#intro[The cost of sharing an index between two points is its entropy at the uniform law times their distance. For three or more points even the geometric coefficient needs explanation. In the plane we will identify it completely. The cost of sharing a uniform letter on a polygon is half its perimeter times the entropy of the letter.]

== Keeping the lowest weights <sec-label-weights>

For a tensor $T$ with alphabets $A_i$, give each $x_i in A_i$ an integer weight $w_i (x_i)$. Suppose $sum_i w_i (x_i)>=0$ on the support of $T$. Let $T_0$ agree with $T$ where this sum is zero and vanish elsewhere.

#lem([A specialization],key:"label-degeneration")[
  Every spectral value satisfies $F(T_0)<=F(T)$.
]

#proof[
  Multiply the local basis vector at $x_i$ by $s^(w_i (x_i))$ for a nonzero rational $s$. The resulting tensor is polynomial in $s$, of degree at most some $D$, even though the individual maps may have poles. Its $n$th power has constant coefficient $T_0^n$. Interpolate at $n D+1$ distinct nonzero rationals. Every summand is a restriction of $T^n$, including the interpolation scalar. The error in logarithmic value is at most $g(I)log(n D+1)$ by #xr("spectral-subset"). Divide by $n$ and pass to the limit.
]

#lem([A triangle],key:"triangle-label")[
  On three sites one has
  $ 2g(\{a,b,c\})<=d(a,b)+d(b,c)+d(c,a). $
]

#proof[
  Take one $q$-wire on each side, with labels $i,j,k in \{1,...,q\}$. Each vertex knows its incident pair. Expand
  $ (i+k-2j)^2 = i^2+k^2+4j^2+2i k-4i j-4j k. $
  Each monomial uses at most two variables, so it can be assigned to a vertex knowing those labels. Use #xr("label-degeneration") to keep the triples in arithmetic progression. Every pair determines the triple. Thus after local reindexing the result is a single common label. At least $q^2 slash 2$ triples occur, since $i,k$ may be any pair of the same parity. Divide the value bound by $log q$ and let $q$ tend to infinity.
]

== Where can a letter be read? <sec-copying-label>

Suppose $T$ has a label $h$ with $q$ possible values which can be read at every site of a nonempty set $A$. Precisely, a function of the basis index at each such site gives $h$, with all readings equal on the support. One may expose these readings as extra indices by local linear maps with left inverses. Let $T^+_B$ append the same index at a new set $B$ of readers. Other legs there, if any, remain unchanged.

#prop([Extending a label],key:"copy-label")[
  In any spectral space
  $ F(T^+_B)<=F(T)+(g(A union B)-g(A))log q. $
]

#proof[
  Add one reader $z$ at a time, enlarging $A$ after each step. One old reader suffices by a wire when $A$ is a singleton. For $r>=2$ old readers, number them $1,...,r$. Use letters from zero to $q-1$. Give old reader $i$ a new variable $v_i$ and reader $z$ a new variable $y$ in this range. Put $a_1=1-r$ and $a_i=1$ otherwise.

  *One linear equation.* Starting from $T$, append these variables with the condition
  $ y=h+sum_i a_i v_i. $
  This costs at most one additional common label of size $L=2r(q-1)+1$ on $A union \{z\}$. In fact the expression $y-h-sum_i a_i v_i$ lies between $-r(q-1)$ and $r(q-1)$. It is a sum of local integer weights, with $-h$ assigned to reader one. Extract the constant term in its Laurent monomial by interpolation at $L$ distinct nonzero rational numbers. The extra label supplies the same evaluation choice to every site involved. Each site emits its variable with the corresponding local monomial as coefficient. Include the interpolation scalar at one reader and sum out the evaluation choice. This gives the desired array by exact restriction.

  *Two quadratic specializations.* On the remaining support
  $ (y-h)^2=y^2-h^2-2sum_i a_i h v_i. $
  This is a sum of local weights because all old readers know $h$. Keep the zero weight, so $y=h$ and $sum_i a_i v_i=0$. On this support
  $ sum_i a_i v_i^2=sum_(i=2)^r (v_i-v_1)^2. $
  A second use of #xr("label-degeneration") forces all $v_i$ to agree. Their common value is free and independent of the old data. The resulting tensor is $T^+_(\{z\}) Delta_A (q)$. Consequently
  $ F(T^+_(\{z\}))+g(A)log q<=F(T)+g(A union \{z\})log L. $
  Repeat on $T^n$, treating its word as one letter of size $q^n$. The new $L$ has $log L=n log q+O(1)$, which proves the claim. Zero inputs and singleton alphabets are immediate.
]

#cor([An overlap inequality],key:"label-overlap")[
  For finite sets $A,B$ with nonempty intersection,
  $ g(A union B)+g(A sect B)<=g(A)+g(B). $
]

#proof[
  Take the diagonal on $A$, reading it on $A sect B$, and append it on $B$. Use #xr("copy-label").
]

#cor([A bound for a tour],key:"label-tour")[
  If $x_1,...,x_n,x_(n+1)=x_1$ is any tour visiting a nonempty finite set $S$, then
  $ g(S)<=frac(1,2) sum_(i=1)^n d(x_i,x_(i+1)). $
]

#proof[
  Start with two points and the return edge. Insert each successive new vertex $z$ between consecutive vertices $a,b$. By #xr("label-overlap") the increase in $g$ is at most $g(\{a,b,z\})-d(a,b)$, hence at most half the increase in length by #xr("triangle-label"). The same argument for a single old vertex is the wire rule. Repeated points can be removed by the triangle inequality.
]

== The planar law <sec-label-perimeter>

For a convex polygon $K$, write $g(K)$ for $g$ of its vertices. A segment is assigned twice its length as perimeter, and a point zero.

#thm([Planar common labels],key:"half-perimeter")[
  On any spectral plane and for any nonempty finite $S$, put $K=Hull(S)$ and $u_theta=(cos theta,sin theta)$. Then
  $ g(S)=frac(perim(K),2)
     =frac(1,2) integral_0^(2 pi) max_(x in S) ⟨ x,u_theta ⟩ d theta. $
  Neither homogeneity of the full value nor rotation invariance of its other evaluations is needed.
]

#proof[
  Adding a point of $K$ leaves $g$ unchanged. With the other sites fixed, the cost of the extra leg is convex in its location by #xr("one-leg"). At any old vertex one can duplicate the index for free, and deleting the leg always recovers the old tensor. The upper bound follows by a tour of the vertices.

  We use translation invariance, which holds on every plane by the bounded convex function argument of #xr("flat-choice"). Adding a segment by Minkowski addition increases $g$ by at least its length. Indeed let $S$ be the vertices of $K$ and adjoin successively the translates $S+j v$, $1<=j<=n$. The union of the last two translates intersects all those already present in at least $S+(j-1)v$. By #xr("label-overlap"),
  $ n norm(v)<= g(K+[0,n v])
     <= g(K)+n(g(K+[0,v])-g(K)). $
  The lower bound uses one pair of vertices. Divide by $n$ and let $n$ tend to infinity.

  Let $v_i$ be the directed edge vectors of the polygon in order. The difference body satisfies
  $ K+(-K)=sum_i [0,v_i]. $
  To see it, project on any oriented line. As we follow the polygon, the sum of the positive increments is exactly the difference between the largest and smallest projection. This identifies the support functions on both sides. A compact convex body is determined by its supporting half-spaces.

  Place one label leg for every ordered pair of vertices $x,y$, first at $x$ and then at $-y$. The convex hull at the midpoints is $(K+(-K)) slash 2$. By the segment estimate, #xr("coupled-move") and the tour bound,
  $ frac(1,2) sum_i norm(v_i)
    <=g((K+(-K)) slash 2)
    <=frac(g(K)+g(-K),2)
    <=frac(perim(K),2). $
  The ends are equal. Each of $g(K),g(-K)$ must attain its own upper bound.

  Finally the length of the projection in direction $u_theta$ is the sum of the two support functions in opposite directions. It is also $sum_i max(0,⟨ v_i,u_theta ⟩)$. Integrating the latter over a full circle gives $2 sum_i norm(v_i)$. This proves the formula, including segments and points by the stated conventions.
]
== Nonuniform letters <sec-block-law>

Until now the letter was counted by the logarithm of the alphabet size. We recover the entropy of an arbitrary law by looking at words with given counts. Let $I$ be the full set of sites of a tensor, and let the nonempty set $A subset.eq I$ read a label $j$. Denote the part with label $j$ by $T_j$.

#thm([Entropy at the readers],key:"reader-entropy")[
  For any probability law $p$ supported on nonzero parts,
  $ F(T)>=g(A) H(p)+sum_(j:p_j>0) p_j F(T_j). $
  If all the sites are readers, the maximum of the right side over $p$ equals $F(T)$.
]

#proof[
  First take rational probabilities, and let $n$ range over multiples of their common denominator. Project at one reader in $T^n$ onto the words with counts $n p_j$. There are $M=n! slash product_j (n p_j)!$ such words, and all readers see the same one. By #xr("copy-label") the word can be exposed at the remaining sites at additional cost at most $(g(I)-g(A))log M$. Now every site can sort the word by the same permutation, applied to all its local factors, and keep the original word as an extra index. The result is the product
  $ Delta_I (M) product_(j:p_j>0) T_j^(n p_j). $
  Indeed for each retained word the sorted part is identical. Subtract the bound on the additional cost and use $n^(-1)log M -> H(p)$ by Stirling's formula. Continuity gives all real probabilities.

  When all sites read the label we have a direct sum. If $g(I)>0$, exponentiating the values divided by $g(I)$ gives a sum of positive reals. The elementary entropy variational formula for the logarithm of that sum gives equality, with $p_j$ proportional to $exp(F(T_j) slash g(I))$ on nonzero parts. At scale zero all values vanish.
]

#ex([A bit on three sites])[
  For an equilateral triangle of side one the common bit costs $3 log 2 slash 2$. If two sites know an additional letter with three possibilities and the third receives it as well, the increase in cost is at most $log 3 slash 2$. The difference of the two perimeters controls an operation on an arbitrary tensor carrying the letter, even when its different parts contain very different residual information.
]

#source[The planar integral is exactly #raw("Flat.w844658") in project 11, #raw("P/M82827.lean"). See #raw("P/M03577.w385255") and #raw("P/M03774.w385255") for the common-label formula. For the copying argument compare OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_], Proposition 5.2, and #link("https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=10")[_Arithmetic tensor geometry_], §4. The proof here specializes to the plane and uses the polygonal difference body directly.]

#problems[
#exercise([Seeing only some of a choice])[
  Take a cyclic tour and subdivide a single edge by two new sites. Starting from the original readers, estimate the cost of appending the same readable letter first at one new site and then at the other. Compare both orders of insertion.
]
#exercise([An infinitesimal variation])[
  For a polygon with a fixed list of distinct extreme vertices $x_i$, compute the derivative of half its perimeter when vertex $i$ has velocity $v_i$. Recover the same derivative from the integral in #xr("half-perimeter") by ignoring the finitely many tie directions.
]
]
