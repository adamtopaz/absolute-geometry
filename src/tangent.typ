#import "style.typ": *

= Tangents and curvature <ch-tangent>

#intro[Two geodesics issuing from one point may separate faster and faster. On passing to first order their separation at equal times is linear. We show that the region between the two limiting rays then has a Euclidean metric. This proves a curvature inequality for the original space and explains how an actual half-plane appears in its tangent.]

== Magnifying a point <sec-spectral-tangent>

Work in a geodesic spectral space $X$, with values $F$. Fix $o in X$. Magnify all distances by $n$ and look only at sequences $x_n$ with $n d(x_n,o)$ bounded. To make all limits simultaneously fix a free ultrafilter on the positive integers and use its limit for bounded real sequences. Equivalently one can take a common convergent subnet in the product of the compact intervals bounding the quantities in question.

#defn([A tangent space],key:"tensor-tangent")[
  Identify two sequences if the limit of $n d(x_n,y_n)$ is zero. Use that limit as distance between their classes. Write $Y$ for the resulting metric space. For any finite list of these points define
  $ F_Y (T;x) = lim_"ultra" n F(T;x_n). $
  Here $x_n$ on the right denotes the entire list of representatives at stage $n$.
]

The value is bounded before taking the limit by #xr("wire-box") and independent of representatives by #xr("wire-move"). The argument with scales in #xr("spectral-geodesic") gives a spectral space, modular if $X$ was modular. Interpolate sequences pointwise to obtain segments. They still represent points of $Y$ by convexity of distance. The same construction works for any family of pointed spectral spaces with any positive rescalings, on sequences of bounded rescaled distance to the base points.

#prop([Contraction to first order],key:"first-order-map")[
  Put $j(x)=([o,x]_(1 slash n))_n$ in $Y$. Then for any placed tensor
  $ F_Y (T;j(x))<=F(T;x). $
  In particular $j$ is nonexpanding. Every constant-speed segment $alpha$ from $o$ determines a ray $a(s)=(alpha(s slash n))_n$, $s>=0$, using arbitrary bounded representatives at the finitely many undefined terms. It has the original speed. For two such rays,
  $ d_Y (a(s),b(s))=s lim_(h arrow.r 0+) frac(d_X (alpha(h),beta(h)),h). $
]

#proof[
  Apply #xr("coupled-move") with all starting points at $o$ and fraction $1 slash n$. The assertion about distance is the case of a binary wire. The speed follows from distances on each segment. The quotient in the limit is nondecreasing in $h>0$ by #xr("spectral-busemann") and lies between zero and the sum of the two speeds. Thus its ordinary one-sided limit exists.
]

We do not assert that $j$ is an embedding. Several directions can coincide to first order.

== The sector of two rays <sec-ray-sector>

#lem([Affine interpolation],key:"sector")[
  Suppose $a,b$ are constant-speed rays from the same point in a geodesic spectral space and $d(a(s),b(s))=c s$. Then there is a map from the quadrant to that space taking the axes to the given rays and all affine segments to segments with their affine parameters. Its distances come from a positive semidefinite quadratic form on $RR^2$.
]

#proof[
  Put $G(u,v)=[a(u+v),b(u+v)]_(v slash (u+v))$ away from the origin and give the origin its prescribed image. For two parameter pairs let $(u,v)$ be their weighted mean. Take the same weighted division point $w$ of their images. By #xr("spectral-busemann"), applied with the corresponding points on each of the two rays,
  $ d(a(u+v),w)<=c v, quad d(w,b(u+v))<=c u. $
  Their sum must be $c(u+v)$. Uniqueness of division points gives $w=G(u,v)$, also when $c=0$. The formula shows continuity, including at the origin.

  For interior $p$ and any vector $h$, let $N_p (h)$ be the speed of $G(p+s h)$ for small $s$. This is well defined by the segment property. For another interior point $q$ write $q=(1-t)p+t z$ with $0<t<1$ and $z$ still interior, extending the segment slightly. Compare $G(q+s h)$ with $G(q)$ by interpolating to the common point $G(z)$ from $G(p+s h slash (1-t))$ and $G(p)$. Convexity gives $N_q (h)<=N_p (h)$. Reverse the roles to get equality.

  The common speed is a seminorm. Homogeneity follows from changing the parameter and the triangle inequality from testing two displacements in a sufficiently small neighborhood. On the interior we have $d(G(p),G(q))=N(p-q)$ and continuity extends this to the boundary. Apply #xr("spectral-norm").
]

== One-sided first variation <sec-angle>

Take a unit-speed segment $gamma$ defined near zero, $o=gamma(0)$ and $z in X$. Write $L(s)=d(gamma(s),z)$ and $B=L(0)$. This is a convex, one-Lipschitz distance function. In the tangent let $A(s)$ be the full line from $gamma$, allowing either sign of $s$, and $Q(t)$ the ray from the segment $[o,z]$ of speed $B$. In particular $Q(1)=j(z)$.

#lem([First variation in the tangent],key:"first-variation")[
  With $t>=0$,
  $ d_Y (A(s),Q(t))^2 = s^2+B^2 t^2+2 s t B b(s), $
  where $b(s)=L'_+(0)$ for $s>0$ and $b(s)=L'_-(0)$ for $s<0$. At zero the mixed term vanishes.
]

#proof[
  Assume $B>0$. For $s>=0$ the sector lemma gives the formula with some constant $b$ in place of $b(s)$. Since $A(s)=j(gamma(s))$ on the original segment, contraction gives $s^2+B^2+2s B b<=L(s)^2$ for small $s>0$. Hence $b<=L'_+(0)$.

  Conversely, compare $gamma(s slash n)$ to $z$ through $[o,z]_(1 slash n)$. After multiplying the triangle inequality by $n$ and taking the limit we obtain
  $ d_Y (A(s),Q(1))>=B+s L'_+(0). $
  For small positive $s$ we can square and let $s$ decrease to zero after dividing the difference by $s$. This gives $b>=L'_+(0)$. Reverse the parametrization of $gamma$ for the negative ray. If $B=0$ the result is immediate.
]

#thm([Nonpositive curvature],key:"spectral-cat")[
  Every geodesic spectral space satisfies
  $ d([a,b]_t,z)^2<=(1-t)d(a,z)^2+t d(b,z)^2-t(1-t)d(a,b)^2. $
  In particular it is $CAT(0)$. For any four points,
  $ d(a,c)^2+d(b,e)^2<=d(a,b)^2+d(b,c)^2+d(c,e)^2+d(e,a)^2. $
]

#proof[
  Parametrize the segment from $a$ to $b$ by arclength, centered at its midpoint, assuming its length is $2r>0$. By contraction and #xr("first-variation"),
  $ d(a,z)^2+d(b,z)^2
    >=2r^2+2B^2+2r B (L'_+(0)-L'_-(0)). $
  The last term is nonnegative by convexity. This proves the midpoint bound. Equivalently $s mapsto L(s)^2-s^2$ is midpoint convex on every segment in arclength. Continuity gives convexity, which is exactly the asserted comparison at every fraction. This is the squared-distance characterization of $CAT(0)$.

  For the second statement take $m$ the midpoint of $a,c$. Use
  $ d(b,e)^2<=2d(b,m)^2+2d(e,m)^2 $
  and apply the midpoint bound twice.
]
== When two sectors fit together <sec-half-plane>

Suppose $B>0$, $L$ is differentiable at zero and $b=L'(0)$ has absolute value less than one. Put
$ v=(-B b,B sqrt(1-b^2)). $
The two sector maps give a candidate map $G$ on the Euclidean upper half-plane by using coordinates $(s,0)+t v$ with $t>=0$ and either sign of $s$. They agree on the ray $t v$. Each sector separately is isometric by #xr("first-variation").

#prop([A tangent half-plane],key:"spectral-half")[
  The map $G$ is isometric on the whole half-plane, with $G(s,0)=A(s)$ and $G(v)=j(z)$.
]

#proof[
  The map is nonexpanding since a straight segment between sectors can be split where it crosses the common ray. We prove that each horizontal line maps to a geodesic line. For a point $p=(s,0)+t v$ let $x$ be its ordinary first coordinate. In the positive sector we have
  $ lim_(R arrow.r infinity) (R-d(G(p),A(R)))=x $
  by the Euclidean formula. In the negative sector the analogous limit using $A(-R)$ equals $-x$. Each other limit is bounded from below in the limit inferior by the corresponding Euclidean value since $G$ is nonexpanding. The sum of the two quantities is at most zero by the triangle inequality on the line $A$. Thus both limits have the indicated Euclidean values everywhere. The first is a limit of one-Lipschitz functions. Horizontal distances are therefore preserved.

  Fix $p$ in the positive sector and let $q$ vary on any horizontal line, parametrized by its first coordinate. The function
  $ d(G(p),G(q))^2-norm(p-q)^2 $
  is convex by #xr("spectral-cat") on the horizontal geodesic just proved. It is bounded above by zero on the real line, hence constant. The constant is zero by choosing $q$ in the positive sector. The case of $p$ in the other sector follows in the same way.
]

The distinction between the two derivatives has a geometric meaning. At a branch point in a tree, distance to a third branch has a corner. The two sectors are then degenerate and no plane is forced. At a differentiability point with a strictly intermediate slope we obtain a plane after a second magnification.

#cor([Taking the derivative of all costs],key:"local-plane")[
  Suppose a convex Euclidean region in $RR^2$ is embedded isometrically by $G$ in a spectral space. Let $c$ be an interior point. There is a homogeneous spectral value $Phi$ on the whole plane given on a placement $x$ by
  $ Phi(T;x)=lim_(h arrow.r 0+) frac(F(T;G(c+h x)),h). $
  Here the notation means that each $x_i$ is mapped to $G(c+h x_i)$. If all $c+x_i$ are in the region, then
  $ Phi(T;x)<=F(T;G(c+x)). $
  Modularity is preserved.
]

#proof[
  Convexity along simultaneous segments from $c$ makes the quotient nondecreasing in $h$, so it has a finite nonnegative limit. Wire distances in the rescaled placements are exactly Euclidean. Closedness on each finite list, as in #xr("tensor-tangent"), gives a spectral space with the asserted monotonicity. Replacing $h$ by $lambda h$ proves homogeneity for positive dilations. The zero dilation is immediate.
]

#source[The squared and quadrilateral inequalities are #raw("P/M37047.v990159") and #raw("w098123") of project 11. For the tangent construction compare #raw("P/M18208.w773758"), and for the last dilation compare #raw("P/M51174.w712004"). The sector argument follows the method of §4 of #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_]. Here one-sided derivatives give both curvature and the criterion for fitting the sectors together.]

#problems[
#exercise([First variation on a tripod])[
  Parametrize a path through the vertex of a tripod by arclength and take $z$ on the remaining branch. Compute both derivatives in #xr("first-variation"). At which values of the parameter does the midpoint inequality become an equality?
]
#exercise([Variance on a flat])[
  Let $p_i$ be finitely many points of a convex Euclidean region embedded isometrically in a space satisfying #xr("spectral-cat"). For probability weights $lambda_i$ and $p=sum_i lambda_i p_i$, show that every point $w$ of the ambient space satisfies
  $ d(w,p)^2<=sum_i lambda_i (d(w,p_i)^2-norm(p-p_i)^2). $
  Use induction, grouping the first two points.
]
]
