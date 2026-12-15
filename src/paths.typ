#import "style.typ": *

= The metric of nested observations <ch-paths>

#intro[An extra bit of information has size $log 2$. We will use this size as a *squared* length. On a chain of successive refinements this convention gives an honest Euclidean orthant with a preferred cone inside it. Gluing the cones along common faces gives a useful first metric, but four equally likely outcomes already force us to enlarge the space.]

== Flags and their profiles <sec-observation-flags>

Fix a finite experiment $A$. Denote the constant and full observations by $0$ and $1$. For a strictly increasing chain
$ 0=X_0 ≺ X_1 ≺ dots ≺ X_k $
in the refinement order of #xr("partition-sheaf"), consider coordinates $t_1>=dots>=t_k>=0$. Regard this point as the flag $x$ observing $X_i$ at levels $t_(i+1)<s<=t_i$, with $t_(k+1)=0$, and observing $0$ above $t_1$. Equal consecutive coordinates delete an intermediate partition. A last coordinate zero deletes the last partition. For now only positive levels are used.

#defn([Energy],key:"flag-energy")[
  Put $h_i=H(X_i)$ and $b_i=h_i-h_(i-1)=H(X_i ∣ X_(i-1))$. All $b_i$ are positive by strict positivity of the sample masses. Define the profile $l_x (h)=t_i$ for $h_(i-1)<h<=h_i$, zero for $h>h_k$. The energy of $x$ is
  $ e(x)=integral_0^infinity l_x (h)^2 dif h = sum_i b_i t_i^2
       =integral_0^infinity 2s H(x(s)) dif s. $
  For flags supported on a common chain the pairing is $integral_0^infinity l_x l_y dif h$. Their squared distance on that chain is $integral_0^infinity (l_x-l_y)^2 dif h$.
]

The second integral for energy follows by summing the contributions of all increments present at level $s$. If $x$ and $y$ are on independent experiments, let $x ⊕ y$ observe both at each positive level of the independent product. Then $e(x ⊕ y)=e(x)+e(y)$ by addition of entropies. The flag $u(X)$ of an observation is $X$ on $(0,1]$ and constant above. It has energy $H(X)$.

The flags form a sheaf by descent of the partitions at each level. Indeed a presentation on a refining experiment involves finitely many intervals. Descent on these intervals gives a flag on the original sample, since order is detected by surjectivity. The profile and energy are unchanged by any refinement of the sample. Two different flags can have the same profile, as seen by the two coordinates in an independent pair of fair bits.

#source[In project 11, #raw("M64137.lean"), lines 49–97, #raw("w536605") in the file's notation is the uniform average of minus the logarithm of the mass of the block containing the sample. This equals Shannon entropy by grouping equal blocks. Its setoids are ordered with equality at the bottom, so lattice meet there is joint observation here. For a positive flag the nonpositive levels in the file are prescribed to be equality. The supremum in #raw("v538031") recovers $l_x$ up to endpoints. Thus the integrals #raw("w401833") and #raw("w368385") give exactly the pairing and distance on a common chain.]

== The intrinsic path metric <sec-path>

Inside each cone use the line element
$ dif s^2=sum_i b_i dif t_i^2. $
Gluing over common faces is consistent, since consecutive entropy increments telescope. Define $d_0$ by the infimum of lengths of finite broken lines in these cones. This is a metric. For example the coordinates $t_i-t_(i+1)$, indexed by the corresponding nonconstant partitions and extended by zero off the chain, give an injective map into a finite Euclidean space. It is Lipschitz on each cone with a uniform constant because there are finitely many cones.

#prop([Isometry on a chain],key:"chain-isometry")[
  Each cone is isometrically embedded for $d_0$.
]

#proof[
  Fix a chain with increments $b_i$. Map each $u(Z)$ to the vector with entries
  $ (b_i-H(X_i ∣ X_(i-1),Z)) slash b_i $
  and extend linearly on cones. This is well defined on faces. It gives the original coordinates on the chosen cone, since $Z=X_j$ reveals the first $j$ steps and provides no additional information once $X_(i-1)$ is known for $i>j$.

  Along a second chain $Z_j$ put $m_(i j)$ equal to the decrease in $H(X_i ∣ X_(i-1),Z_j)$ from $j-1$ to $j$. This is nonnegative by #xr("maximum-ent"). The rows sum to at most $b_i$. By the chain rule in the other order,
  $ m_(i j)=H(Z_j ∣ Z_(j-1),X_(i-1))-H(Z_j ∣ Z_(j-1),X_i). $
  Thus the columns sum to at most $H(Z_j ∣ Z_(j-1))=c_j$. The matrix of the linear map on this cone is $(m_(i j) slash b_i)$. By Cauchy–Schwarz
  $ sum_i frac((sum_j m_(i j) t_j)^2,b_i)
      <=sum_(i,j) m_(i j) t_j^2 <= sum_j c_j t_j^2. $
  The map to weighted Euclidean space is nonexpanding on every broken line and fixes the chosen cone, as claimed.
]

#thm([Bounds by conditional information],key:"conditional-distance")[
  If $T$ is an observation determined by both $X$ and $Y$, then
  $ H(X ∣ Y)+H(Y ∣ X) <= d_0 (u(X),u(Y))^2 <= H(X,Y)-H(T). $
]

#proof[
  For the upper bound let $J=X ∨ Y$. Use the intermediate point of the cone through $T,J$ whose coordinates are one up to $T$ and one half from $T$ to $J$. In a common refinement of the chains through $T,X,J$ and $T,J$ its distance from $u(X)$ is $sqrt(H(J)-H(T)) slash 2$. The same calculation for $Y$ gives a path of the required length. Omit repetitions if needed.

  For the lower bound write $V=H(X ∣ Y)+H(Y ∣ X)$ and define
  $ f(Z)&=H(X ∣ Y)-H(X ∣ Y,Z), \
    g(Z)&=H(Y ∣ X)-H(Y ∣ X,Z). $
  Along any chain $Z_i$ their successive increments are nonnegative and at most the entropy increments $c_i$ by the same chain rule used in #xr("chain-isometry"). Thus for $a_i=Delta f_i-Delta g_i$ we have $abs(a_i)<=c_i$ and $sum_i abs(a_i)<=V$. Interpolate $f-g$ on each cone by $sum_i a_i t_i$. It is well defined and has squared gradient norm $sum_i a_i^2 slash c_i<=V$. Its two values at the specified points differ by $V$, so $V<=sqrt(V) d_0 (u(X),u(Y))$. This proves the bound, including the trivial case $V=0$.
]

#cor([Equality cases])[
  If $Y ≼ X$, the squared distance is $H(X)-H(Y)$. If $X,Y$ are independent it is $H(X)+H(Y)$, and the flag with height one half for their joint observation is a midpoint. More generally equality of the two bounds holds exactly when $X$ and $Y$ are conditionally independent given $T$.
]
#proof[
  Subtracting the lower bound from the upper gives $H(X,T)+H(Y,T)-H(X,Y,T)-H(T)$. Use #xr("maximum-ent"). In the independent case the upper bound path for constant $T$ is minimizing.
]
== A short circuit on four outcomes <sec-short-circuit>

Recall one definition of a CAT(0) space. It is a geodesic metric space in which, for the midpoint $m$ of $P,Q$ and any $Z$,
$ d(m,Z)^2 <= frac(d(P,Z)^2+d(Q,Z)^2,2)-frac(d(P,Q)^2,4). $
The inequality forces every midpoint to be unique by taking $Z$ to be another midpoint. Hence geodesics are unique by subdivision.

#thm([Obstruction to the intrinsic metric],key:"four-obstruction")[
  For four equally likely outcomes the glued space is not CAT(0). Moreover a map into a CAT(0) space preserving distances on every chain must shrink some pair by a factor at most $0.99038$.
]

#proof[
  Use bits for this calculation, rescaling all distances by the same constant. Write $U$ for the full observation. Near an interior point of the ray through $u(U)$ the space is a product of a short line interval with the neighborhood of the tip of a Euclidean cone on a metric graph. Indeed there are finitely many cones. Near this point only the ones containing that ray occur, and we may split each orthogonally along it. Proper nonconstant partitions index the normal directions of their two-dimensional faces. Every maximal chain has a two-block cut, a three-block partition, then $U$. It gives one sector, so edges join comparable partitions.

  The diagram is one circuit of this graph. A vertical stroke separates blocks of a partition.
  #v(5pt)
  #let hue=green
  #let blue=rgb("#315275")
  #let edge(a,b,c)=line(start:a,end:b,stroke:1.2pt+c)
  #let vertex(x,y,t,c)=place(top+left,dx:x - 30pt,dy:y - 8pt,block(width:60pt,height:16pt,inset:1pt,fill:c,radius:3pt,align(center+horizon,text(font:display,size:10.4pt,fill:white,weight:"bold",t))))
  #align(center)[#box(width:364pt,height:108pt)[
    #place(top+left)[#edge((105pt,11pt),(259pt,11pt),hue)]
    #place(top+left)[#edge((259pt,11pt),(330pt,54pt),hue)]
    #place(top+left)[#edge((330pt,54pt),(259pt,97pt),hue)]
    #place(top+left)[#edge((259pt,97pt),(105pt,97pt),blue)]
    #place(top+left)[#edge((105pt,97pt),(34pt,54pt),blue)]
    #place(top+left)[#edge((34pt,54pt),(105pt,11pt),hue)]
    #vertex(105pt,11pt,[1|234],hue)
    #vertex(259pt,11pt,[1|2|34],hue)
    #vertex(330pt,54pt,[2|134],hue)
    #vertex(259pt,97pt,[13|2|4],blue)
    #vertex(105pt,97pt,[13|24],blue)
    #vertex(34pt,54pt,[1|24|3],blue)
    #place(center+horizon)[#text(font:display,size:12pt,weight:"bold",fill:blue)[$4 alpha + 2 beta approx 355.52 degree$]]
  ]]
  #v(4pt)
  For comparable entropies $a<b<2$, the vectors of the two partitions have inner product $a$. Projecting each orthogonally to $u(U)^perp$ gives angle $theta$ with
  $ cos theta=sqrt(frac(a(2-b),b(2-a))). $
  In fact the projected inner product is $a-a b slash 2$ and the two squared norms are $a-a^2 slash 2$ and $b-b^2 slash 2$. Every three-block partition has $b=3 slash 2$. The entropy of a singleton cut is $h=2-3 slash 4 log_2 3$ and that of a balanced cut is one. Thus the two edge lengths are
  $ alpha=arccos sqrt(frac(h,3(2-h))), quad beta=arccos frac(1,sqrt(3)). $

  The circuit has length $L=4 alpha +2 beta<2 pi$. Indeed $3^5<2^8$ gives $h>4 slash 5$, whence $cos(2 alpha)>-5 slash 9> -1 slash sqrt(3)=cos(pi-beta)$, with both angles in $(0,pi)$. It is a shortest circuit. The graph is bipartite and two distinct two-block cuts have at most one common three-block refinement, excluding four-cycles. A six-cycle contains at most one balanced cut since two distinct balanced cuts have full joint observation. Hence it has at least four edges of length $alpha>beta$. A longer cycle has length at least $8 beta>2 pi$.

  Every arc of length at most $L slash 2$ on this circuit is minimizing in the graph. A shorter path would yield a shorter simple circuit. Between two points at a common small radius $r$ at angular distance $phi<=L slash 2<pi$, the distance in the cone is $2r sin(phi slash 2)$. To see this, unfold each traversed sector. A path avoiding the tip has angular variation at least $phi$, and shortening its angular travel to the shortest arc can only shorten its length, by the polar line element $dif r^2+r^2 dif theta^2$. A path through the tip has length at least $2r$. Choosing $r$ small enough also excludes any shortcut outside the product neighborhood. Opposite directions therefore admit two distinct minimizing chords.

  Finally choose four equally spaced directions on the circuit at radius $r$. The sides have length $s=2r sin(L slash 8)$ and the diagonals $d=2r sin(L slash 4)$. A map isometric on chains is nonexpanding on broken lines. In any CAT(0) space the sum of the two squared diagonals is at most the sum of the four squared sides, by applying the midpoint inequality on one diagonal to both remaining vertices and using the triangle inequality. Hence at least one diagonal has image length at most $sqrt(2)s$. Its ratio to the original length is at most
  $ frac(sqrt(2)s,d)=frac(1,sqrt(2) cos(L slash 8)) approx 0.990373. $
  For a numerical bound without relying on the displayed rounding, use $1.58496250<log_2 3<1.58496251$, obtained by summing $log x=2 sum_(j>=0) t^(2j+1) slash (2j+1)$ with $t=(x-1) slash (x+1)$ through $j=16$ and bounding the tail geometrically. Substitution in the half-angle formulas for $cos(alpha slash 2+beta slash 4)$ gives $0.99037<sqrt(2)s slash d<0.99038$.
]

The obstruction concerns the intrinsic distance on the finite flag space. It leaves room for a map into a larger space which is isometric on each chain. We shall construct the larger space from lattices of linear subobjects. Comparability and independence impose especially strong conditions on such maps. For arbitrary pairs it is essential to allow the new metric to differ from the path metric.

#source[See project 11, #raw("M68071.lean"), lines 36–65, for norms, distances of comparable observations and orthogonality in the independent case. The four-outcome calculation is a test of our first metric. The filtered target of the source satisfies a CAT(0) inequality, as in #raw("M44698.lean") and #raw("M44585.lean").]

#exercises()

#exercise([Three outcomes])[
  Show that for three outcomes the intrinsic metric is CAT(0) for arbitrary positive masses. Hint: near the full ray the normal sections are a collection of rays joined at their endpoints. Give a global product or convex-subset description.
]

#exercise([Entropy loss on a noisy bit])[
  For the coupling in #xr("sec-couplings") calculate the upper and lower bounds for $d_0^2$ in bits. Compare them with the square of the distance obtained by taking two successive segments through the joint observation.
]

#exercise([Orthogonal projection])[
  For a chain $X_i$, determine whether the nonexpanding map in #xr("chain-isometry") necessarily has its image in the cone of decreasing nonnegative coordinates. If needed compose with nearest-point projection in weighted Euclidean space to obtain a retraction.
]
