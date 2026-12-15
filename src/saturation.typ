#import "style.typ": *
#let VO=$V otimes_K cal(O)_C$

= Returning to the trivial bundle <ch-saturation>

#intro[At a marked point we have two fibers. The modified bundle has a canonical slope filtration, while the input $Z_v$ lives on the fiber of the trivial bundle. To compare them, transport the subspaces at the generic point first. Then extend each as a saturated subbundle. A calculation with jets shows that this procedure is visible to the rank geometry.]

== Two extensions of a generic subspace <sec-two-extensions>

Use the notation of #xr("ch-bundles"). Let $eta$ be the generic point of $C=bb(P)^1_K$. Both bundles $E$ and $VO$ have the same generic fiber $V otimes_K K(C)$. For $0<=j<=2m+1$ put
$ B_j=E^[j]_eta sect (VO). $
This intersection means that a local section of the trivial bundle belongs to $B_j$ if its generic value lies in $E^[j]_eta$. It is the saturation of the slope subspace inside the trivial bundle.

#prop([Saturation],key:"sat-sheaf")[
  Each $B_j$ is a subbundle of the trivial bundle, with locally free quotient. The operation is reversible,
  $ E^[j]= (B_j)_eta sect E. $
  Away from the marks the two subbundles agree. At every point,
  $ B_j (-D_0) subset.eq E^[j] subset.eq B_j (D_0). $
]

#proof[
  The quotient $E slash E^[j]$ is locally free by #xr("canonical-HN"). Hence a section of $E$ belongs to $E^[j]$ precisely when its generic value does. This proves reversibility. Intersect #xr("bundle-sandwich") with the common generic subspace for the two bounds.

  The map $VO arrow.r E(D_0) arrow.r (E slash E^[j])(D_0)$ has kernel $B_j$. On either standard affine line the source and target are free by #xr("bundle-splitting"). The kernel and image are free over the principal ideal domain $K[t]$, so the image is a projective quotient. For arbitrary rank, freeness of a submodule follows by well ordering an ambient basis. At each basis element take the ideal of possible last coefficients of vectors supported up to that element. Lift one generator for each nonzero ideal. The lifts form a basis by elimination of the last nonzero coefficient and the absence of infinite strictly descending sequences.
]

For a subbundle $B$ of the trivial bundle use the following notation for its numerator sections,
$ Gamma_f (B)=H^0 (C,B(f-1)) subset.eq V otimes S_(f-1) quad (f>=0). $
The usual degree of the twist in this notation is $f-1$. We will need to recognize $Gamma_f (B_j)$ in the distinguished lattices of subspaces.

#thm([A finite test for saturation],key:"sat-formula")[
  For $0<=j<=2m+1$ and $f>=0$,
  $ Gamma_f (B_j)=braces(s in W^f:Q^2 s in S_(f+2m-j) A_j). $
  Here multiplication of subspaces means the span of all products. In particular the left side is distinguished.
]

#proof[
  The case $f=0$ has zero source. For $f>=1$ the index $f+2m$ is at least $j$. In the presentation by numerators the section $Q^2 s$ automatically satisfies all the order conditions. Its generic value as a section of the twist of $E$ differs from $s$ by a nonzero scalar in the function field after trivializations. Thus $s$ belongs to $Gamma_f (B_j)$ precisely if $Q^2 s$ belongs to the sections of the slope subbundle in index $f+2m$. These are $S_(f+2m-j) A_j$ by #xr("canonical-HN"). The test uses an inverse image of a finite sum of scalar matrix images.
]

The two copies of $Q$ have different origins. One clears the poles in the numerator description, and one ensures that even the strongest zero condition at each mark will hold. In particular, evaluating $A_j$ directly at a mark can miss a whole fiber.

#ex([A common factor])[
  With a single mark, $R_1=1$ and $Z_1$ scalar of weight zero, $E$ is trivial. The numerator space $A_2$ is $u_1 V$. All these numerators vanish at the mark, yet $B_2$ is the whole trivial bundle. In the finite test every $s$ qualifies.
]

== Recovering all fibers and their jets <sec-sat-jets>

At a $K$-point $P$ choose a local parameter given by a ratio of linear forms. For $q>=1$ let $J_(P,q)(B)$ denote the image of $B$ in the length-$q$ jets of the trivial bundle, written in the chosen parameter as a subspace of $W^q$. At $q=1$ this is the fiber $B|_P$ inside $W$. Put $J_(P,0)(B)=0$.

#lem([Removing a base point],key:"remove-base")[
  For $1<=j<=2m+1$, the sections $Gamma_j (B_j)$ generate $B_j (j-1)$ at every point. At each $K$-point the image of $Gamma_(j+q-1)(B_j)$ in length-$q$ jets is $J_(P,q)(B_j)$, in the corresponding local frames.
]

#proof[
  The sections $A_j$ lie in $Gamma_j (B_j)$. Away from the marks they generate by #xr("canonical-HN"). At a mark of radius $R$ take an affine coordinate $t$ centered there. Write $d=2R$. In polynomial coordinates of degree at most $j-1$, the germs of $A_j$ generate a module containing $t^d B_j$ in the local frame, since $E^[j]$ contains $B_j (-D_0)$ and the numerator map contributes a second factor of order $R$.

  For any germ $b$ of $B_j$ write $t^d b=sum_i c_i (t) s_i (t)$ with $s_i$ from $A_j$ and $c_i$ regular germs. Replace each $c_i$ by its Taylor polynomial through degree $d+q-1$. The resulting polynomial is divisible by $t^d$. After division it has degree at most $j+q-2$ and agrees with $b$ modulo $t^q$. Its generic value is in $(B_j)_eta$, so homogenization gives a section in $Gamma_(j+q-1)(B_j)$. This proves the jet statement, also away from the marks by taking $d=0$.

  To see generation of the stalk even in infinite rank, take $q=1$ and perform the same division. The remainder after truncating the $c_i$ is a sum of regular multiples of the original $s_i$ after division by $t^d$. Thus $b$ belongs to the module generated by $Gamma_j (B_j)$ itself. No finite generation assumption is needed.
]

#thm([The extended family of filtrations],key:"every-fiber")[
  For each $P in C(K)$ set
  $ hat(Y)_P (s)=B_(e(s))|_P, $
  where $B_j$ for $j>2m+1$ means the whole trivial bundle. Then
  + $hat(Y)_P$ agrees with $Y_P$ at an ordinary point.
  + Its weight law is the slope law of #xr("sec-measure-slopes") at every $P$, including the marks.
  + Each cut with $1<=j=e(s)<=2m+1$ is the image of $Gamma_j (B_j)$ under evaluation at $P$. For finite rational input, all these cuts are finite rational questions.
]

#proof[
  At an ordinary point $A_j$ gives the whole fiber of $E^[j]$, which there agrees with $B_j$. At every point the evaluation statement follows from #xr("remove-base"). Its kernel is $ell_P Gamma_(j-1)(B_j)$ since division by a vanishing linear factor preserves the generic subspace. Thus the rank of the image is independent of $P$. At an ordinary point it is $q_j$. Nesting follows from that of the slope subbundles. Finiteness follows from #xr("sat-formula") and the definition of a finite rational question.
]

The formation of $B_j$ also gives a way of extending the map $P |-> U_j (P)$ to the marks. In finite dimension it is the usual extension into a Grassmannian by properness. Here the explicit section test replaces any appeal to a parameter space of infinite-dimensional subspaces.

== The degree of a moving subspace <sec-moving-degree>

#defn([A test subbundle],key:"test-subbundle")[
  A test subbundle $B$ of $VO$ has locally free quotient. We require that all $Gamma_f (B)$ be distinguished and that $Gamma_d (B)$ generate $B(d-1)$ for some $d>=1$. This includes the zero and full bundles and all the $B_j$.
]

For any $f>=d$ the sections of index $f$ still generate. The kernel of evaluation at any $K$-point is given by division as above. Hence the rank $r_B$ of the fiber is independent of $P$ and
$ r(Gamma_f (B))-r(Gamma_(f-1)(B))=r_B quad (f>=d). $
For smaller $f$ the difference is between zero and $r_B$. Consequently
$ b(B)=sup_(f>=0) (f r_B-r(Gamma_f (B))) $
is finite, nonnegative and computed by any $f>=d-1$. We call $-b(B)$ the degree of $B$ in real rank. The sign agrees with the degree of a subbundle of the trivial bundle.

#prop([Rank of a jet space],key:"fiber-jet-rank")[
  For each test subbundle the space $J_(P,q)(B)$ is distinguished of rank $q r_B$. It is given by truncation of sections in index $d+q-1$ for $q>=1$.
]

#proof[
  Express a germ by the local generators from $Gamma_d (B)$ and truncate its scalar coefficients modulo $t^q$. The resulting products give the claimed index after homogenizing. The kernel consists of $ell_P^q Gamma_(d-1)(B)$ by division. The last $q$ rank increments of the space of sections are all $r_B$.
]

#source[Compare project 11, #raw("M91655.w977455") and #raw("M49581.w629235"), #raw("w515711") and #raw("v565840"). The filtration $hat(Y)_P$ is evaluation of #raw("M49581.h"), including at a mark. The definitions of fiber, rank, negative degree and jets occur in #raw("M27842.w657597") as #raw("v892529"), #raw("v857391"), #raw("v201174") and #raw("w324956"). We work with subbundles generated in a bounded twist, which suffices for the slope filtration.]

#problems[
#exercise([A moving line])[
  For the three-line example of #xr("sec-p1-evaluate"), show $B_2 iso cal(O)_C (-1)$. Compute $b(B_2)$ with the given normalized rank and identify the extended fiber at each mark.
]

#exercise([A choice of parameter])[
  Prove that changing the local parameter by an invertible series changes $J_(P,q)(B)$ by a triangular scalar matrix. Show that this matrix preserves any direct sum of increasing coefficient conditions of the form $L_v$.
]
]
