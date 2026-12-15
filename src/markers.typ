#import "style.typ": *
#let marked-square()={
  let unit=10pt
  let xy(x,y)=(106pt+unit*x,66pt-unit*y)
  let a=xy(-8,-3)
  let b=xy(8,-3)
  let c=xy(0,5)
  let d=xy(0,-11)
  let corners=(a,c,b,d)
  align(center,block(width:212pt,height:196pt)[
    #place(top+left,polygon(a,c,b,fill:rgb("#eef6f3")))
    #for i in range(4) {
      place(top+left,line(start:corners.at(i),end:corners.at(calc.rem(i+1,4)),stroke:0.72pt+green))
    }
    #for (p,q) in ((a,b),(c,d)) {
      place(top+left,line(start:p,end:q,stroke:(paint:warm,thickness:0.72pt,dash:"dashed")))
    }
    #place(top+left,dx:86pt,dy:46pt,rect(width:40pt,height:40pt,stroke:0.6pt+green))
    #place(top+left,dx:96pt,dy:56pt,circle(radius:10pt,stroke:0.7pt+green,fill:rgb("#badbd1")))
    #for pt in corners {
      place(top+left,dx:pt.first()-2pt,dy:pt.last()-2pt,circle(radius:2pt,fill:ink))
    }
    #for (x,y,v) in ((13pt,92pt,[$A$]),(192pt,92pt,[$B$]),(102pt,1pt,[$C$]),(102pt,181pt,[$D$])) {
      place(top+left,dx:x,dy:y,text(size:9.6pt)[#v])
    }
    #place(top+left,dx:104.6pt,dy:64.6pt,circle(radius:1.4pt,fill:green))
    #place(top+left,dx:112pt,dy:100pt,text(size:8pt,fill:warm)[$(0,-3)$])
  ])
}

= A square with marked diagonals <ch-markers>

#intro[Four outer points will control the geometry of an arbitrary collection of inner points. The important feature is uniformity. The same error estimate must work for every tensor placed at the inner points, even if its dimensions are chosen after the points.]

== A quantitative test <sec-marker-setup>

Take the four marked points
$ A=(-8,-3), quad B=(8,-3), quad C=(0,5), quad D=(0,-11). $
They form a square with diagonals $A B,C D$. Its upper triangle contains the entire square $I=[-2,2]^2$. In particular the unit disk is inside it with room to spare.

#marked-square()

Let $Lambda$ be a finite set consisting of these four marks and any points of $I$. A placement $i$ in a geodesic spectral space is *normalized* if
$ d(i(x),i(y))<=norm(x-y) $
for every pair except the two diagonals. We usually suppress $i$ in distances and write
$ Delta=d(A,B)+d(C,D). $
By #xr("spectral-cat") the sum of the squared diagonals is at most $4 dot 128=512$, hence $Delta<=32$.

#lem([A variance estimate],key:"flat-variance")[
  Suppose $G$ embeds a convex Euclidean region isometrically in a geodesic spectral space. Let $p=sum_i lambda_i p_i$ be a convex combination in that region. For any ambient point $w$ one has
  $ d(w,G(p))^2<=sum_i lambda_i (d(w,G(p_i))^2-norm(p-p_i)^2). $
]

#proof[
  Subtract $norm(p)^2$ from the function $d(w,G(p))^2$. On each segment the correction terms in #xr("spectral-cat") and the Euclidean squared norm cancel, making the difference convex. Apply Jensen's inequality and use the Euclidean variance identity.
]

Here and below the constants in $O$ for the marked square are numerical and independent of the number of sites and of the space. Write $p^*=p+(0,3)$.

#lem([The inner points in a tangent],key:"marked-sites")[
  Suppose $Delta>=32-gamma$ for sufficiently small $gamma>0$. In a tangent $Y$ there is an isometric embedding $G$ of the upper half-plane such that the contraction $j$ of #xr("first-order-map") satisfies
  $ d_Y (j(i(p)),G(p^*))=O(gamma^(1 slash 8)) quad (p in Lambda sect I). $
  In particular the estimate is simultaneous for all inner points.
]

#proof[
  Put $l=d(A,B)$ and $l'=d(C,D)$. Since
  $ (l-16)^2+(l'-16)^2<=32 gamma, $
  both lengths are $16+O(sqrt(gamma))$. Parametrize $A B$ by arclength centered at its midpoint, writing the point with coordinate $s$ as $a(s)$. For either $P=C$ or $P=D$,
  $ d(a(s),P)^2<=128-l^2 slash 4+s^2 $
  by #xr("spectral-cat"). As the two distances sum to at least $l'$, we get
  $ L(s)=d(a(s),C)=8+O(sqrt(gamma)+s^2) quad (abs(s)<=1). $

  Take $r=gamma^(1 slash 4)$ and choose a differentiability point $s_0$ of $L$ with $abs(s_0)<r$. Comparing secant slopes to $-2r$ and $2r$ gives $abs(L'(s_0))=O(r)$. For small $gamma$ this is less than one. Take the tangent at $a(s_0)$ and use #xr("spectral-half"). In its upper half-plane the images of $A,B,C$ have coordinates
  $ (-l slash 2-s_0,0), quad (l slash 2-s_0,0), quad
    L(s_0)(-b,sqrt(1-b^2)), $
  where $b=L'(s_0)$. These differ from $A^*,B^*,C^*$ by $O(r)$.

  Write $p$ as a convex combination of $A,B,C$. The distances from $j(i(p))$ to the three ideal vertices in the half-plane are bounded by the Euclidean distances from $p$ to those vertices before translation, plus $O(r)$. Indeed $j$ is nonexpanding and all three original comparisons are among the normalized pairs. In #xr("flat-variance") the sum of the weighted squared differences is therefore at most $O(r)$, since the triangle is bounded. This proves the estimate.
]

#thm([Uniform comparison with a plane],key:"plane-bridge")[
  Given $epsilon>0$, for small enough $gamma>0$ the condition $Delta>=32-gamma$ gives a single homogeneous spectral plane $Psi$ satisfying
  $ Psi(T;x)<= F(T;i(x))+epsilon sum_v log q_v $
  for all tensors placed at inner sites $x_v in Lambda sect I$ with alphabet sizes $q_v>=1$. If $F$ is modular the plane belongs to $K$ of #xr("flat-choice"). The sizes may be reduced to those of any box containing the support.
]

#proof[
  Apply #xr("local-plane") at $(0,3)$ in the half-plane of #xr("marked-sites"). The point corresponding to an inner position $x_v$ before taking this last derivative is $G(x_v^*)$. Move each to $j(i(x_v))$ by #xr("wire-move"), at total cost $O(gamma^(1 slash 8)) sum_v log q_v$. Contraction to the first tangent bounds the resulting value by $F(T;i(x))$. Restriction and padding give the support assertion.
]

The order of the two magnifications matters. The first provides a flat region in which the original sites have approximate representatives. The second gives exact homogeneity for placements of arbitrary size.
== Interpolation in the original space <sec-interior-interpolation>

Suppose the four corners of $I$ belong to $Lambda$. In the original space define $f:I -> X$ by linear geodesic interpolation along the bottom and top edges, followed by interpolation on verticals. On a vertical the Lipschitz constant is at most one by convexity of distance between the two horizontal segments. On a horizontal it is at most one by the same convexity applied to verticals.

#lem([Filling the inner square],key:"square-fill")[
  Under the assumptions of #xr("marked-sites"),
  $ abs(d(f(x),i(p))-norm(x-p))=O(gamma^(1 slash 32)) $
  uniformly for $x in I$ and $p in Lambda sect I$.
]

#proof[
  Initially all inner sites are carried by $j$ within $O(delta)$ of the ideal points, with $delta=gamma^(1 slash 8)$. Therefore distances between them have error $O(delta)$, using the normalized upper bounds.

  For clarity, consider one step of interpolation between representatives $U,V$ of $u,v$. Suppose their tangent images have errors $O(e)$ and their distances to each $i(p)$ have upper bounds $norm(u-p)+O(e)$ and $norm(v-p)+O(e)$. Then $d(U,V)>=norm(u-v)-O(e)$ by contraction. For $Z=[U,V]_t$ and $z=(1-t)u+t v$, #xr("spectral-cat") gives
  $ d(Z,i(p))^2<=norm(z-p)^2+O(e). $
  Moreover $d_Y (j(Z),G(u^*))<=t norm(u-v)+O(e)$ provided $d(U,V)<=norm(u-v)+O(e)$, and similarly at $v$. Thus #xr("flat-variance") places $j(Z)$ within $O(sqrt(e))$ of $G(z^*)$. Contraction gives the matching lower estimate for $d(Z,i(p))$, with error $O(sqrt(e))$.

  For the first step take $e=delta$, and for the second $e=sqrt(delta)$. The required upper bound for the distance between interpolation endpoints holds by normalization on the first step and by the vertical Lipschitz bound on the second.
]

== The cost of a fine mesh <sec-mesh-motion>

Put a square mesh of spacing $1 slash m$ on $I$ with $m>=2$ integral, using every mesh vertex as an inner site. Inside $[-1,1]^2$ subdivide each coarse cell into $h^2$ fine squares. Thus there are $g=2m h$ fine squares along each side, and each fine square has half side $t=1 slash g$. Write $x_a$ for its center and $b_a$ for the lower left corner of the *coarse* cell containing it. For each direction $u in \{e_1,-e_1,e_2,-e_2\}$ form
$ x_(a u)=x_a+t u, quad c_(a u)=b_a+u. $
The first point is a side midpoint. The second belongs to the fixed mesh in $I$. We compare interpolation from the center toward this fixed site with the actual side midpoint. On a boundary of $[-1,1]^2$ round a side midpoint down to a coarse vertex in the transverse coordinate, retaining the boundary coordinate. Write $y_(a u)$ for that vertex.

#thm([Total cost of moving side indices],key:"mesh-motion")[
  For each $m$ take $gamma$ small enough that the error in #xr("square-fill") is at most $m^(-3)$. Whenever $Delta>=32-gamma$, simultaneously for all $h>=1$,
  $ sum_(a,u) d([f(x_a),i(c_(a u))]_t, f(x_(a u))) = O(g slash m). $
  At each boundary incidence $d(f(x_(a u)),i(y_(a u)))<=2 slash m$.
]

#proof[
  The boundary assertion follows directly from #xr("square-fill"). For one incidence abbreviate $Z=f(x_a)$, $P=f(x_(a u))$, $C=i(c_(a u))$, $l=d(Z,C)$. Then $abs(l-1)<=3 slash m$, $d(Z,P)<=t$ and $E=t+d(P,C)-l>=0$. Apply #xr("spectral-cat") and expand $d(P,C)^2$ about $l$, using $abs(d(P,C)-l)<=t$. We obtain
  $ d([Z,C]_t,P)^2<=t^2 (l-1)^2+2 t l E. $

  We estimate the sum of the $E$ by following each row in its given direction. Within a coarse cell $C$ is fixed. Distance to it is one-Lipschitz along the row. Hence length minus the drop of that distance is nonnegative and additive on consecutive intervals. The sum on the disjoint forward half intervals is at most the defect on the entire coarse interval.

  At the two endpoints, replace the distances by Euclidean ones with error at most $m^(-3)$ each. The Euclidean distance is $sqrt(w^2+b^2)$ where $abs(b)<=1 slash m$ is the constant transverse displacement, and $w>=1-1 slash m$ decreases by $1 slash m$. Since
  $ 0<=1-frac(w,sqrt(w^2+b^2))<=frac(b^2,2w^2)<=2 slash m^2, $
  the Euclidean defect is at most $2 slash m^3$. There are $4g dot 2m$ directed coarse intervals. Thus $sum E<=32g slash m^2$. Using $l<=3$, Cauchy–Schwarz and $t=1 slash g$ in the squared bound proves the result.
]

The error on one segment cannot simply be charged to each fine cell. A fixed position error multiplied by $g^2$ would overwhelm a boundary term of size $g$. Adding the defects before taking square roots is what keeps the estimate valid for arbitrarily fine subdivisions.

#source[For the displaced square and the uniform comparison see #raw("P/M16933.v209279") in project 11. For the use of a mesh compare #raw("P/M20778.lean") and Rodgers, #link("https://doi.org/10.5281/zenodo.25220760")[_An arithmetic system of measured subspaces_], §4.2. Here both applications use the same four outer points. Keeping the first derivative of the Euclidean distance on a coarse interval gives the $O(g slash m)$ estimate.]

#problems[
#exercise([Rates])[
  Give a numerical $c>0$ such that it suffices to take $gamma=c m^(-96)$ in #xr("mesh-motion"). Explain why the exponent is immaterial for uniformity in $h$.
]
#exercise([The boundary matching])[
  Verify that the rounded ends of the $h$ fine rows in each coarse row coincide at each side, and that the distance between the two resulting boundary vertices is exactly two in the model plane. Do the same for columns.
]
]
