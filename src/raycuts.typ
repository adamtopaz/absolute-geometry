#import "style.typ": *

= Cuts along a ray <ch-raycuts>

#intro[We now need a vector space of mass one. It is the interval between the target and the source at the origin, after adjoining the target to the source. To cut it in a direction $e$, test a linear inequality at every point of a ray. The proof that the positive and negative directions exhaust the space is a lattice calculation. A second calculation tells us when they are disjoint.]

== Splitting an intermediate space <sec-midpoint-split>

Keep the notation of #xr("ch-interior"). In particular $A_B (a)=S(a) or B$. We shall use equality and inclusion between distinguished subspaces, obtained by strictness from the corresponding size statements.

#thm([Splitting a midpoint],key:"label-split")[
  Let $a$ be any label and $h$ any displacement of labels. For any bottom $B$,
  $ A_B (a)=(A_B (a) and A_B (a+h)) or (A_B (a) and A_B (a-h)). $
  Dually, if $H$ is a finite join of sources and $D(a)=H and K(a)$, then
  $ D(a)=(D(a) or D(a+h)) and (D(a) or D(a-h)). $
]

#proof[
  Fix $eta>0$, a positive integer $k$, and $epsilon>0$. Take the pairs of labels
  $ a+h+i eta, quad a-h-i eta, quad -k<=i<=k, $
  whose midpoint is always $a$. Choose a common bottom $B'<=B$ by #xr("deep-interpolation") with the sum of all losses below $epsilon$. Write $X_i,Y_i$ for the two spaces $A_(B')$ at these labels. The first list increases and the second decreases. In the lattice they generate we have
  $ ⋀_(i=-k)^(k-1) (X_i or Y_(i+1))
      =X_(-k) or Y_k or ⋁_(-k<i<k) (X_i and Y_i). $
  Indeed this is an identity of two chains, as in #xr("sort-pairs"). On zeros and ones it records where the first chain becomes one relative to where the second becomes zero.

  The left side contains $S(a-eta slash 2)$ by #xr("convex-labels"). Add $B$ and measure over $B$. The end terms on the right have total dimension at most
  $ e^(-k eta) (r(S(a+h),B)+r(S(a-h),B)) $
  by height scaling. Each middle term after adding $B$ lies in $A_B (a+h)$ if $i<=0$, or in $A_B (a-h)$ if $i>=0$. Intersecting it with $A_B (a)$ costs the corresponding interpolation loss. Directed differences contract under sums in each argument, so the error for the sum is at most $epsilon$ plus the end bound. Let $epsilon$ decrease to zero and $k$ grow, then take $eta$ down to zero by height continuity. This proves the first identity. The second follows by #xr("dual-rank").
]

== The two half-rays <sec-opposite-rays>

Fix any bottom $B=⋂_l K(d_l)$. Abbreviate $A(a)=A_B (a)$ and put $mu(X)=r(X,B)$ for $X>=B$. The basic case $B=K(0,0)$ gives an interval of mass one and a simple formula for sizes,
$ [B,A(0,0)], quad mu(A(xi,c))=exp(c+norm(xi)^2 slash 2). $
We use the notation $A(xi,c)$ for $A((xi,c))$. In any finite interval above $B$ we can speak of sums, intersections and size modulo $B$, as in #xr("finite-relative").

#defn([Cut in a direction],key:"ray-cut")[
  For a vector $e in E$, threshold $b in RR$ and base label $a=(xi,c)$ define
  $ R_e (b;a)=⋀_(y>=0) A(a+y(e,-b)). $
  When the bottom needs to be specified we write $R_e^B$. For $B=K(0,0)$ put $F_e (b)=R_e (b;(0,0))$.
]

The term at $y=0$ gives a finite upper bound for the meet. Intersect every other term with it first. By #xr("lattice-complete") the meet is obtained as a decreasing limit of finite meets. Rational parameters suffice, by continuity of the spaces on the ray. The cuts decrease with $b$ and are left-continuous. Indeed a space lying in all earlier cuts lies in each fixed term at the limiting threshold by continuity in height.

#prop([Exhaustion by opposite cuts],key:"ray-cover")[
  $ R_e (b;a) or R_(-e) (-b;a)=A(a). $
]

#proof[
  Write $h=(e,-b)$. Choose a finite set of parameters on either ray, including zero, bounded by $Y$. Apply #xr("deep-interpolation") to the chosen points on each segment from $a$ to $a plus.minus Y h$, with a common deeper bottom $B'$ and total error below $epsilon$. By #xr("label-split") the two spaces
  $ A_(B') (a) and A_(B') (a+Y h),
    quad A_(B') (a) and A_(B') (a-Y h) $
  sum to $A_(B') (a)$. Add $B$ to both. Each can be intersected with all of its required intermediate spaces over $B$, with total size lost below $epsilon$ by subadditivity. The resulting sum lies in the sum of the prescribed finite meets. Let $epsilon$ go to zero. Exhaust both rays by finite meets and use continuity of the join in the finite interval.
]

#lem([Separation at a strict gap],key:"ray-gap")[
  If $b>b'$, any finite join of $R_e (b;a_i)$ and any finite join of $R_(-e) (-b';a'_i)$ intersect in $B$. The base labels can be arbitrary, including different on the two sides.
]

#proof[
  First take $B=K(0,0)$. Choose $b'<m<b$ and put $D_+=K(y e,-y m)$ and $D_-=K(-y e,y m)$. Before adding the bottom, use
  $ U=⋁_i S(a_i+y(e,-b)), quad V=⋁_i S(a'_i+y(-e,b')). $
  The scalar law gives
  $ r(U,D_+)&<=e^(-y(b-m)) sum_i mu(A(a_i)), \
    r(V,D_-)&<=e^(-y(m-b')) sum_i mu(A(a'_i)). $
  Indeed the vector difference for each pair is fixed. Intersecting $U,V$ with their respective targets thus costs a vanishing amount, even after adding the bottom.

  The modified spaces have zero intersection modulo $B$. To see this work inside $H=U or V$. Set $X=H and B$ and $Y_±=H and D_±$. By the target identity in #xr("label-split"),
  $ (X or Y_+) and (X or Y_-)=X. $
  Two representatives agreeing modulo $B$ differ by an element of $X$, since they belong to $H$. Therefore their common image is zero. The original cuts lie below $U or B,V or B$ for each $y$. Pass to the limit using contraction of intersections to obtain the assertion.

  By #xr("label-translation") and #xr("bounded-size") the same argument holds for any single target $K(d)$, since translating the starting labels and the bottom together leaves the displacements unchanged. For a meet $B$ of targets each cut above $B$ is contained in the corresponding cut above each $K(d_l)$ by its definition. The preceding conclusion puts the intersection of the two joins in every $K(d_l)$, as desired.
]
== Comparing different starting points <sec-ray-local>

#thm([Restriction to a new base],key:"localize-ray")[
  In a common finite interval over $B$ we have
  $ R_e (b;a) and A(a') &<= R_e (b;a'), \
    R_e (b;a+c) and A(a) &= R_e (b;a) quad (c>=0), \
    R_e (u;a) and R_f (v;a) &<= R_(e+f) (u+v;a). $
]

#proof[
  Set $D=R_e (b;a) and A(a')$. For every $t<b$, the join $D or R_e (b;a')$ is disjoint modulo $B$ from $R_(-e) (-t;a')$ by #xr("ray-gap"). It lies in $A(a')$. By #xr("ray-cover") and modularity its size is at most $mu(R_e (t;a'))$. Take $t$ up to $b$ using left continuity. The join has the size of $R_e (b;a')$, proving containment. For the second equality the opposite inclusion uses monotone heights.

  For the last assertion, the intersection on the left lies in $A(a+y(e,-u))$ for all $y>=0$. Restrict the $f$ cut to that new base by the first assertion and use its term at parameter $y$. The result lies in $A(a+y(e+f,-u-v))$. Intersect over $y$.
]

#cor([A test with one distant target],key:"distant-target")[
  For $B=K(0,0)$, $t<m$ and $y>=0$ put
  $ D_y=(S(a) and K(y e,-y m)) or B. $
  Then $r(D_y,R_e (t;a))->0$ as $y->infinity$.
]

#proof[
  Take $u<l<t$. In the proof of #xr("ray-gap") with thresholds $t,u$ and middle slope $l$, include $S(a) and K(y e,-y m)$ in the first join of sources. It is already in $K(y e,-y l)$, so the loss on this side is unchanged. In applying the dual identity take $H$ to contain the extra source $S(a)$ as well. This gives
  $ mu((D_y or R_e (t;a)) and R_(-e) (-u;a))
    <= mu(A(a))(e^(-y(t-l))+e^(-y(l-u))). $
  The dimension of $D_y or R_e (t;a)$ is consequently at most $mu(R_e (u;a))$ plus the displayed bound, by #xr("ray-cover"). Subtract $mu(R_e (t;a))$, let $y$ tend to infinity, and then let $u$ tend up to $t$.
]

== Reconstructing a displaced subspace <sec-reconstruct-ray>

Write $a+(e,0)$ for the base shifted in its vector coordinate, keeping its height. The next formula is the bridge from a scalar matrix rank to the law of a cut.

#thm([Reconstruction along a direction],key:"ray-reconstruct")[
  For every base $a$ and vector $e$,
  $ A(a+(e,0))= ⋁_(b in RR) R_e (b;a+b). $
]

#proof[
  The term at parameter one in the definition of each ray cut gives containment in the left side. For the reverse fix $delta>0$ and set $a'=a+(e,0)-delta$. Take an increasing grid $b_0,...,b_m$ of mesh at most $delta$. Put $X_i=R_e (b_i;a')$, $Y_i=R_(-e) (-b_i;a')$. Each pair sums to $A(a')$, with $X_i$ decreasing and $Y_i$ increasing. Hence
  $ A(a')= Y_0 or X_m or ⋁_(i=0)^(m-1) (X_i and Y_(i+1)). $
  Indeed $X_i=X_(i+1) or (X_i and Y_(i+1))$ by modularity, so one starts with $X_0 or Y_0$ and substitutes.

  The term of $Y_(i+1)$ at parameter one lies in $A(a+b_(i+1)-delta)<=A(a+b_i)$. Consequently the $i$th intersection lies in $R_e (b_i;a+b_i)$ by #xr("localize-ray"). The two end tails have vanishing size as $b_0 -> -infinity$, $b_m -> infinity$, using parameter one in each ray and height scaling. This proves the required containment for $A(a')$. Let $delta$ decrease to zero.
]

#source[For the split, the ray formula and applications compare Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=101")[_An arithmetic system of measured subspaces_], Lemmas 5.12–5.13. Here the arbitrary base is retained throughout to describe how the laws vary when the starting vector changes. The proof of localization uses left continuity directly at the requested threshold.]

#problems[
#exercise([A change of direction scale])[
  Prove $R_(s e) (b;a)=R_e (b slash s;a)$ for $s>0$. Determine $R_0 (b;a)$ on both sides of zero and at zero.
]
#exercise([Tails from a single point])[
  For $a=(xi,c)$ bound $mu(R_e (b;a))$ by the size of a single space in the meet. Minimize this bound for $b>⟨xi,e⟩$. Apply the same estimate to the opposite direction to obtain the other tail.
]
]
