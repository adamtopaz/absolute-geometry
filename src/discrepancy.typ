#import "style.typ": *
#let rel=math.op("rel")
#let err=math.op("E")

= The discrepancy of a linear map <ch-discrepancy>

#intro[The geometry of the marked line uses a coefficient field. We now take that field to be the rationals and ask how the heights of the input filtrations constrain the output at a rational point. A basic cancellation is useful here. When we change the integral model at a prime, the degrees of a kernel and an image change, and the index of the map changes with them. The combination left over measures the real cost of the map.]

== Subspaces in a modified model <sec-model-arity>

Use the comparison data of #xr("comparison-data") and the height of #xr("global-height"). All rational subspaces in this part are finite questions. For a modification $nu$ as in #xr("modification") write $N_p$ for the local point, using $O$ off its finite support. On $m$ coordinates use the direct sum of $m$ copies. For $S subset.eq W^m$ set
$ e_p (S)=ell_(P_p (S))(N_p^(⊕ m)), quad
    h_nu (S)=h(S)-sum_p e_p (S) log p. $
The direct sum has finite second moment by the direct sum of the relative weight laws. Its degree is zero. Hence $h_nu (W^m)=0$, and $h_nu$ is additive on direct sums. In arity one $h_nu (S)=-ardeg_nu (S)$. Write
$ D_nu (X)=integral_RR h_nu (X(s)) dif s=-F_nu (X). $
In contrast with the original height, a modified height can be negative.

#defn([Modified index],key:"new-index")[
  For a rational matrix $g$ put $K=S sect kerop g$ and $T=g S$. Define
  $ I_p^nu (g,S)&=I_p (g,S)-e_p (S)+e_p (K)+e_p (T), \
    I^nu (g,S)&=sum_p I_p^nu (g,S) log p. $
]

#thm([Positivity of integral indices],key:"model-index")[
  The modified index at $p$ is nonnegative if $g$ is integral at $p$. The chain rules of #xr("index-chain") and #xr("index-rational") hold for the modified indices.
]

#proof[
  First assume $N=N_p$ bounded between $O_(-M)$ and $O_M$. For each subspace $S$ use the profiles
  $ L_S=N^(⊕ m) sect P_p (S)[M], quad B_S=P_p (S)[-M]. $
  Then $B_S<=L_S$ and $rel(L_S,B_S)=e_p (S)+M r(S)$. For integral $g$, $g L_S<=L_T$ because $N$ is a module, and $g B_S<=B_T$. The profile kernel in each case is the corresponding profile on $K$. Splitting the length along $g$ gives
  $ rel(g L_S,g B_S)=e_p (S)-e_p (K)+M r(T). $
  On the other hand the length of $L_T$ over $g B_S$ is
  $ e_p (T)+M r(T)+I_p (g,S). $
  Subtraction gives $I_p^nu (g,S)=rel(L_T,g L_S)>=0$. For matrices integral at $p$ one may also clear any denominator prime to $p$, since multiplication by a unit preserves the profiles. For general $N$ pass from its bounded clippings to the limit by #xr("sec-sub-deg"). The clippings need not have degree zero for the local computation.

  Substitute the definition into the chain rule. The extra terms cancel, using $g(S sect kerop(f g))=g S sect kerop f$. The global sums converge by #xr("sec-rational-index") and finite support.
]

Thus an integral matrix invertible over $ZZ$ has zero modified index on any subspace. The same holds for an integral injection with an integral left inverse, by the chain rule applied to the identity. An example is multiplication on binary forms by a primitive integral linear form. The matrix is split over $ZZ$ since the primitive form can be completed to a unimodular basis of the linear forms.

== The part independent of the model <sec-map-error>

#defn([Discrepancy],key:"map-error")[
  For a rational matrix $g$ and $K=S sect kerop g$ set
  $ err(g,S)=h(K)+h(g S)-h(S)+I(g,S). $
]

#prop([Cancellation and composition],key:"error-chain")[
  For every modification $nu$ and all compatible $f,g$,
  $ err(g,S)&=h_nu (K)+h_nu (g S)-h_nu (S)+I^nu (g,S), \
    err(g,S)+err(f,g S)&=err(f g,S)+err(g,S sect kerop(f g)). $
  The discrepancy is additive for direct sums of maps on direct sums of subspaces. For nonzero $c in QQ$,
  $ err(c g,S)=err(g,S)+r(g S)log abs(c). $
]

#proof[
  The first identity follows by expanding the definitions. In the second use the index chain rule. The three remaining heights on each side agree by the image and kernel identities for the composite. Direct sums follow from additivity. Use #xr("index-multiplier") and a common denominator for scaling.
]

For a coordinate projection $pi$, with its kernel written in the original coordinates or with zero coordinates removed, #xr("global-height") gives
$ err(pi,S)<=0. $
The kernel heights agree in the two presentations by additivity. For a matrix with $n$ output rows and every row sum of absolute values at most $A$, #xr("height-capacity") gives, for any $lambda>0$,
$ err(g,S)<=r(g S)log lambda+n log(1+A slash lambda). $ <row-cost>
For example if the $m$ input coefficients in each row have absolute value at most $H>0$, the choice $lambda=H$ gives $r(g S)log H+n log(1+m)$.

#lem([A lower estimate for an injection],key:"inverse-cost")[
  Suppose $g$ has a rational left inverse $f$ with $m$ output coordinates and absolute row sums at most $A slash H$, for $H>0$. Then
  $ err(g,S)>= r(S)log H-m log(1+A). $
  In particular if $g$ is split integral,
  $ h_nu (g S)>= h_nu (S)+r(S)log H-m log(1+A). $
]

#proof[
  Apply #xr("error-chain") to $f g=1$, giving $err(g,S)=-err(f,g S)$. Use the row estimate with $lambda=1 slash H$. For the last assertion apply #xr("model-index") to the integral splitting.
]

#ex([Multiplication by a vanishing form],key:"primitive-multiply")[
  Let $P=(a:b)$ with coprime integer coordinates, $H=max(abs(a),abs(b))$, and take multiplication by $ell_P=b X-a Y$ on forms of degree less than $m$ in the affine chart. Project away one of the two extreme coefficients so that the resulting triangular matrix has diagonal of absolute value $H$. The other diagonal has entries of absolute value at most $H$. The geometric series for the inverse of this triangular matrix has entries of absolute value at most $1 slash H$, giving a rational left inverse with row sums at most $m slash H$. As the multiplication is split integral,
  $ h_nu (ell_P S)>=h_nu (S)+r(S)log H-m log(1+m). $
  The loss depends on the number of coefficients while the coefficient of $log H$ is exactly the rank.
]

== Comparing two presentations of a quotient <sec-quotient-error>

The following comparison avoids paying for a choice of basis in a kernel. It will be applied when evaluation of a polynomial is factored through evaluation of a Laurent polynomial.

#thm([Comparison by a bounded map],key:"map-comparison")[
  Suppose $S subset.eq W^m$, $T subset.eq W^n$, $g S subset.eq T$ and $f g S=f T$. If $g$ has row sums of absolute values at most $A$, then
  $ err(f g,S)<=err(f,T)+n log(2+A). $
  Here $n$ may be replaced by the number of nonzero rows of $g$. More generally, if the entries of $g$ have absolute value at most $H>0$, one has
  $ err(f g,S)<=err(f,T)+r(f T)log H+n log(2+m). $
]

#proof[
  Set $K=T sect kerop f$ and $J=S sect kerop(f g)$. Consider the map
  $ u:S ⊕ K arrow.r T, quad (x,y) |-> g x-y. $
  It is onto by the hypothesis on the two images. The composite with $f$ has kernel $J ⊕ K$. By #xr("error-chain"),
  $ err(f g,S)=err(f,T)+err(u,S ⊕ K)-err(u,J ⊕ K). $
  Here the extra zero map on $K$ has discrepancy zero.

  On $J ⊕ K$ the transformation $v(x,y)=(x,g x-y)$ preserves the subspace and is its own inverse, so $err(v,J ⊕ K)=0$. Projection to the second coordinate on this direct sum also has discrepancy zero. Its composite with $v$ is $u$. The composite kernel is the graph $G$ of $g$ on $J$. Therefore
  $ err(u,J ⊕ K)=-err(v,G)>=0, $
  since $v$ on $G$ is projection to the first coordinate followed by adjoining zeros. The projection has nonpositive discrepancy. To bound $err(u,S ⊕ K)$, adjoin the rows of $g x-y$ corresponding to nonzero rows of $g$. By #xr("height-graph") this costs at most $log(2+A)$ per such row. Complete the output by keeping the other coordinates of $-y$ and projecting away the unused inputs. Changing signs costs zero by #xr("global-height"). Projection has nonpositive discrepancy. The correction in the chain rule vanishes, since on the kernel of $u$ all the adjoined coordinates are zero. This proves the first inequality. For the second, apply the first to $g slash H$ and use the scaling rule on the composite.
]

#cor([Restriction to the attained image],key:"target-error")[
  For any $T_0$ containing $g S$ one can use
  $ T=T_0 sect f^(-1)(f g S) $
  in #xr("map-comparison"). Thus the term on the right depends on the part of the target of $f$ actually reached.
]

#proof[
  The indicated subspace contains $g S$ and its image is exactly $f g S$.
]

#source[The change of model on subspaces and flags in project 11 is #raw("M69642.w733565") and #raw("w664959"). The local modified index is #raw("w729919"). The discrepancy for integral and rational matrices is #raw("w907786") and #raw("w921249"). The target restriction is #raw("w592511"). Compare #raw("M22145.v454453") and #raw("w418309") for the bounded comparison. Here the proof uses the projection inequality of #xr("global-height").]

#problems[
#exercise([A triangular map])[
  Suppose an upper triangular block matrix has diagonal blocks $f,g$ and acts on a direct sum $S ⊕ T$. Assume $f S$ and $g T$ are the whole of their respective output spaces. Show that the discrepancy of the block matrix is at least $err(f,S)+err(g,T)$. Project its kernel to the second coordinate block and track the index of that projection.
]

#exercise([Rescaling a presentation])[
  Let $S$ be a direct sum of two subspaces. For a map $(f,g)$ on $S$, apply #xr("error-chain") to the diagonal rescaling $(x,y) |-> (x,c y)$. Express the difference between the discrepancies of $(f,c g)$ and $(f,g)$ using the two kernel projections onto the first block and the rank of the image of $g$ on the second summand.
]
]
