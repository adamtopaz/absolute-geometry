#import "style.typ": *

= Two flags across a strip <ch-trapezoids>

#intro[On one chain the coordinates of a flag are lengths. Place one flag on each boundary of a strip. The short segments for any given coordinate, together with the two segments joining their ends, form a trapezoid. The excess length of its slanted side will give the squared distance on the chain. To compare arbitrary flags we shall learn how to extend the two horizontal sides to the left and how to join two strips along a common flag.]

== Extending a common letter <sec-exterior-letter>

Recall the notation of #xr("density-law"). A tensor at sites $V$ with scores $w$ carries a letter $u in U$ readable on $A$. Let $T(z)$ append a copy of $u$ with zero additional score at $z$. Write $g(V,z)$ for the half perimeter after adjoining $z$.

#thm([A lower bound for a copy],key:"symmetric-copy")[
  If a finite group acts transitively on the letter by symmetries of the tensor with scores, then
  $ (g(V,z)-g(V))log abs(U)
    <=Phi_w (T(z))-Phi_w (T)
    <=(g(A,z)-g(A))log abs(U). $
]

#proof[
  The upper bound is #xr("weighted-entropy"). Write $f(z)=Phi_w (T(z))$, $h(z)=g(V,z)$, and $q=abs(U)$. These functions are continuous. We first show, at consecutive equally spaced points $a,p,d$ on the segment from one old reader to $z$,
  $ f(d)-f(p)>=(h(p)-h(a))log q. $ <step-copy>

  *A short list of symmetries.* In power $k$, choose $m=q^k$ elements of the product group with repetitions. We may arrange that for every pair $u,v in U^k$ there are at most $r=O(k+1)$ indices $i$ with $sigma_i u=v$. Indeed take independent uniform elements. The probability of at least $r$ hits for a fixed pair is at most $binom(m,r) m^(-r)<=1 slash r!$ by counting sets of hits. Choose $r$ with $r! > q^(2k)$. For instance a sufficiently large multiple of $k+1$ works, since $r! >= 2^(r-1)$ for $r>=1$.

  *A moving index.* Start with $T^k$. Keep the word $u$ at $p$, give every old leg the same independent index $i$, and put $sigma_i u$ at a moving position $y$. Let $B(y)$ be the weighted value. Its dependence on $y$ is convex by #xr("weighted-motion").

  At $y=p$ the two words together specify the index up to $r$ choices. A reader with $u,i$ can send the position in this list of choices to $p$ for $O(log r)$ by one wire. Thus
  $ B(p)>=k f(p)+h(p)log m-O(log r). $
  In fact one now has the label $i$ everywhere, including at $p$, and the untransformed word at $p$.

  At $y=a$ the letter $u$ can be exposed freely on the segment from the old reader to $p$. Supply $i$ also at $a$ and form the translated word there. Thus
  $ B(a)<=k f(p)+h(a)log m. $
  At $y=d$ use the translated tensor as the original one. Give its word $v$ to $d$ and supply $i$ at the old legs and at $p$. Copy $v$ to $p$ freely from the segment. At $p$ apply $sigma_i^(-1)$ to it, and at the old legs apply the inverse local permutations, retaining $i$. The symmetry preserves coefficients and scores, whence
  $ B(d)<=k f(d)+h(p)log m. $
  Insert these bounds into $2 B(p)<=B(a)+B(d)$, divide by $k$ and pass to the limit. This proves #link(<step-copy>)[the step inequality].

  Subdivide the segment uniformly and sum over interior points $p$. The first difference of $f$ is omitted and the last difference of $h$ is omitted. Both tend to zero with the mesh. A copy at the initial reader is free, giving the lower bound.
]

#cor([Extending to the left],key:"left-extension")[
  Place two full readers at $(0,0)$ and $(0,L)$ with $L>0$, all other legs on the two horizontal rays going right from these readers. Adjoining two full readings at $(-s,0)$ and $(-s,L)$ for $s>=0$ costs exactly $s log abs(U)$ under the same symmetry hypothesis.
]

#proof[
  The joint half perimeter increases by $s$ both for all positions and for the two designated readers alone. The lower bounds telescope since the symmetries extend to a new reading. The upper bound uses the two readers at once.
]

== A scalar between two observation flags <sec-strip>

Fix an experiment and two positive observation flags $x,y$. Use the lists, scale $b=b_j$ and corrections from #xr("ch-samples"). Put both full readings of $u in Omega$ at the left endpoints of a strip of width $L>0$. On the lower side put the class list for $x(t)$ at $(b t,0)$ at every positive break level of $x$. On the upper side do the same for $y(t)$ at $(b t,L)$. The entry for each such tuple is one and all others vanish. Write $T_j (x,y;L)$ for this tensor and put
$ D_(j,L) (x,y)=Phi(T_j (x,y;L))-L log abs(Omega)-c_j (x)-c_j (y). $
We assume a spectral plane, which is translation invariant by #xr("flat-choice"). We will use no arithmetic restriction on this plane in the strip calculation.

One may insert readings at any further finite set of positive levels without changing the value. Indeed the full reader and the next farther reading on that side know the new reading if it is nonconstant. Copy it freely on the intervening segment by #xr("copy-label") and #xr("half-perimeter"). The reverse operation sums out the extra letter.

#prop([One chain],key:"trapezoid-formula")[
  Suppose $x,y$ lie on a common chain. Use the coordinates $xi_i,zeta_i$ of #xr("flag-correction") in the same system of lists of sizes $q_i$. Then
  $ D_(j,L) (x,y)
     &=frac(1,2) sum_i (sqrt(L^2+b^2 (xi_i-zeta_i)^2)-L) log q_i, \
    lim_(j -> infinity) D_(j,L) (x,y)
     &=frac(1,2L) integral_0^infinity (l_x-l_y)^2 dif h . $
]

#proof[
  At each leg split the class list into its prefix coordinates by #xr("list-entropy"). Keep only the farthest occurrence of a coordinate on each side in addition to its reading at the left. All discarded occurrences can be restored for free. The tensor factors over the coordinates. For one coordinate the half perimeter is
  $ frac(1,2) (L+b xi_i + b zeta_i + sqrt(L^2+b^2 (xi_i-zeta_i)^2)). $
  The two horizontal contributions cancel the corrections, giving the formula. Rationalize the difference in the square root and use $b^2=2 slash n$ and $n^(-1)log q_i -> H(Y_i)-H(Y_(i-1))$. These are exactly the interval lengths defining the profiles.
]
#block(width:100%,breakable:false)[
  #align(center)[#box(width:311pt,height:112pt)[
    #place(top+left,dx:17pt,dy:17pt,rect(width:61pt,height:68pt,fill:rgb("#f2f5f5"),stroke:0.65pt+rule))
    #let edge(a,b,c)=place(top+left,line(start:a,end:b,stroke:1.35pt+c))
    #edge((78pt,17pt),(78pt,85pt),ink)
    #edge((78pt,17pt),(169pt,17pt),green)
    #edge((78pt,85pt),(253pt,85pt),green)
    #edge((169pt,17pt),(253pt,85pt),warm)
    #place(top+left,line(start:(169pt,17pt),end:(169pt,85pt),stroke:(thickness:0.6pt,paint:gray,dash:"dashed")))
    #for x in (78pt,169pt,253pt) {
      let y=if x==253pt {85pt} else {17pt}
      place(top+left,dx:x - 2pt,dy:y - 2pt,circle(radius:2pt,fill:ink))
    }
    #place(top+left,dx:76pt,dy:83pt,circle(radius:2pt,fill:ink))
    #place(top+left,dx:113pt,dy:0pt,text(fill:green)[$b zeta_i$])
    #place(top+left,dx:151pt,dy:91pt,text(fill:green)[$b xi_i$])
    #place(top+left,dx:84pt,dy:45pt,[$L$])
    #place(top+left,dx:36pt,dy:45pt,text(fill:gray)[$b R$])
    #place(top+left,dx:220pt,dy:29pt,text(fill:warm)[$sqrt(L^2+b^2 (xi_i-zeta_i)^2)$])
  ]]
  #set text(font:display,size:10pt,fill:gray)
  The two green lengths disappear in the corrections. The remaining cost comes from comparing the slanted edge with the vertical one. Extending to the left by the shaded rectangle will allow the two green endpoints to move through zero.
]

== Bounds without a common chain <sec-two-flags>

For different chains there need be no simultaneous choice of prefixes. Write $d_0$ for the intrinsic length metric of #xr("sec-path"). In the next theorem the limit on a chain is replaced by two bounds, both valid without any assumption of convergence.

#thm([Cost between arbitrary flags],key:"strip-bounds")[
  At every finite stage $D_(j,L) (x,y)>=0$. Moreover
  $ frac((sqrt(e(x))-sqrt(e(y)))^2,2L)
    &<=liminf_(j -> infinity) D_(j,L) (x,y) \
    &<=limsup_(j -> infinity) D_(j,L) (x,y)<=frac(d_0 (x,y)^2,2L). $
]

#proof[
  *Extending the parameters.* Choose separate prefix coordinates for $x$ and $y$. At the two left endpoints the same list $u$ is used, though the two coordinate systems for that list may differ. Fix a large $R>0$. Extend the readers to the left by $b R$ as in #xr("left-extension"), using transitivity of permutations of list places. Keep just the two new full readings and the last occurrence of each coordinate at each end, including at zero for unused coordinates. We can recover the full readings at zero by copying each coordinate along its segment, even when the two systems of coordinates differ.

  Now move the last occurrences to $b s xi_i$ on the lower side and $b t zeta_i$ on the upper side, where $s,t$ may be negative as long as all these abscissas are at least $-b R$. Subtract from the value
  $ (L+b R)log abs(Omega)+s c_j (x)+t c_j (y). $
  The resulting function $C_j (s,t)$ is convex. For $s,t>=0$ it is $D_(j,L) (s x,t y)$ by the preceding construction, where multiplying a flag dilates its levels.

  On the axis $t=0$ the upper coordinates all occur together, so one can recombine them and use the lower coordinate system at both ends. Each trapezoid now has horizontal lengths $b(R+s xi_i)$ and $b R$. Thus
  $ C_j (s,0)=frac(1,2) sum_i (sqrt(L^2+b^2 s^2 xi_i^2)-L)log q_i $
  even for negative $s$ in the domain. The analogous identity holds on the other axis. Both axis derivatives at the origin are zero, so the convex function has a minimum there. This proves finite nonnegativity.

  *The reverse triangle bound.* For any fixed $0<u<1$, take $R$ large enough for
  $ C_j (u,0)<=u C_j (1,1)+(1-u) C_j (0,-u slash (1-u)). $
  Take limits on the axes by the same calculation as for #xr("trapezoid-formula"). It follows that
  $ 2 L liminf_(j -> infinity) D_(j,L) (x,y)
       >= u e(x)-frac(u,1-u)e(y). $
  If $e(x)>=e(y)$, maximize over $u$ to obtain the asserted bound, allowing endpoint limits. Otherwise use the other axis in the convexity argument. No symmetry interchanging the two boundaries of the strip is required.

  *Joining two strips.* Suppose $x,z$ are on one chain and $y$ is arbitrary. We claim that for $L,M>0$,
  $ D_(j,L+M) (x,y)<=D_(j,L) (x,z)+D_(j,M) (z,y). $ <strip-glue>
  Take the product of the two strip tensors, with the upper boundary of the first at the lower boundary of the second. Call their independent lists $u,v$. Use prefix coordinates for $x,z$ on $u$, and use the very same coordinates on $v$ for the readings of $z$. Give each coordinate alphabet the structure of a cyclic group. Let $lambda_i$ be the duration of its reading in $z$.

  On the common boundary the difference $u_i-v_i$ can be read both at zero and at $b lambda_i$. Split off these differences successively, applying #xr("reader-entropy") with the uniform law at each step. Every combination occurs, since $u,v$ are unrestricted and all boundary readings are deterministic. The total entropy contribution is
  $ sum_i b lambda_i log q_i = 2c_j (z). $
  On each final part the differences are fixed. Translate the $u$ coordinates so that they become $v$ coordinates. This is a local permutation at the lower readings precisely because they are prefixes in this system. Sum out all common-boundary legs. For each $v$ there was exactly one $u$, so the result is the strip for $x,y$. The calculation has paid for both corrections at $z$, proving #link(<strip-glue>)[the claim].

  *Optimizing the widths.* Take any broken line from $x$ to $y$ consisting of finitely many chain segments. Discard segments of length zero. Use successive widths $L_i$ proportional to the lengths $d_i$, with sum $L$. Peel off the first segment at each step using the claim. By #xr("trapezoid-formula") the limiting upper bound is
  $ sum_i frac(d_i^2,2L_i)=frac((sum_i d_i)^2,2L). $
  The constant path costs zero. Take the infimum over paths to conclude.
]

#cor([An exact calculation for independent readings],key:"orthogonal-strips")[
  If $x$ and $y$ are pulled back from separate independent experiments, the limit equals $(e(x)+e(y)) slash (2L)$.
]

#proof[
  Use #xr("independent-lists"). The array over the Cartesian product factors into the strip for $x,0$ and the strip for $0,y$. Apply #xr("trapezoid-formula") to each.
]

== Removing the full observation <sec-full-projection>

There is a direction common to every chain, namely $u(1)$, the flag of the full observation. Write $H=H(1)>0$ and introduce the coordinates
$ a_x=frac(1,sqrt(H)) integral_0^H l_x (h) dif h,
  quad r_x=sqrt(e(x)-a_x^2). $
On any chain these are the length of the projection on the full direction and the distance to that direction.

#cor([A bound from two real coordinates],key:"full-projection")[
  For arbitrary flags,
  $ 2L liminf_(j -> infinity) D_(j,L) (x,y)
      >=(a_x-a_y)^2+(r_x-r_y)^2. $
]

#proof[
  In the proof of #xr("strip-bounds") replace the vectors of durations by $xi_i+c$ and $zeta_i+c$ for a fixed real $c$, including all unused coordinates. The value at $(1,1)$ after subtraction is unchanged. Indeed translate the original strip right by $b c$ and extend both full readings to abscissa $-b R$, with $R+c>=0$. This costs $b(R+c)log abs(Omega)$. The change from the extension by $b R$ is canceled by the two corrections, each of which increases by $b c log abs(Omega) slash 2$. Recovering the full readings at $b c$ uses only segments. This works also for $c<0$.

  In the calculation on the axes the limiting energies are now $(a_x+c sqrt(H))^2+r_x^2$ and its counterpart for $y$. The reverse triangle bound of #xr("strip-bounds") applies without change. Thus a lower bound is the squared difference of distances from $(a_x,r_x)$ and $(a_y,r_y)$ to any point of the horizontal axis. When $r_x!=r_y$, take the intersection of the line through the two points with that axis. The points are on the same side of the axis, so the absolute difference is their distance. When the heights coincide, send the point on the axis to infinity.
]

For example, for two unit observations of entropies $h,k$ on a common experiment, the two points are $(h slash sqrt(H),sqrt(h-h^2 slash H))$ and the analogous point for $k$. They lie on the upper semicircle of diameter $sqrt(H)$. The chord bound uses just the two entropies and the entropy of the ambient experiment. By #xr("round-lists") one may always use the experiment generated by the pair, and hence $H=H(X,Y)$.

#source[The correction and the scalar calculation belong to the construction of #raw("P/M53265.w525525") in project 11. For the translation argument with a product of cyclic alphabets see Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=98")[_An arithmetic system of measured subspaces_], Lemma 5.10. The short list of permutations in #xr("symmetric-copy") allows a transitive action with stabilizers. The two coordinate systems and the joining argument give bounds also for incompatible flags.]

#problems[
#exercise([A quantitative limit])[
  On a fixed chain and a bounded set of levels, show that the error in #xr("trapezoid-formula") is $O_L (log(n+1) slash n)$. For independent flags on different samples, what error follows from #xr("independent-lists")?
]
#exercise([A common refinement])[
  For two unit flags $u(X),u(Y)$ on one experiment and any common factor $T$, use #xr("conditional-distance") to show that the limiting upper cost is at most $(H(X,Y)-H(T)) slash (2L)$. Prove equality when the two observations are conditionally independent given $T$ and each determines $T$, using #xr("fiber-lists").
]
]
