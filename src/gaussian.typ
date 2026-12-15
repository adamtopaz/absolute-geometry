#import "style.typ": *

= A Gaussian integral for every matrix <ch-gaussian>

#intro[So far the scalar rank was prescribed and the rank of a matrix depended on a spectral plane and a limiting process. In a Euclidean family the scalar law already forces every matrix rank. The answer uses ordinary Gaussian elimination after a single Gaussian vector has shifted all the row and column heights. In particular the choices of plane and of limiting filter disappear from this calculation.]

== The formula <sec-gaussian-formula>

Let $T$ be a matrix over a field $F$, with column heights $alpha_i$ and row heights $omega_l$. Larger column heights permit more input. Larger row heights ignore more output. For real $u,v$ put
$ T_(u,v)=T_[\{l:omega_l<v\},\{i:alpha_i>=u\}]. $
Use the finite number
$ Z(T;alpha,omega)=integral_(RR^2) rankop_F (T_(u,v)) exp(u-v) dif u dif v. $
It is at most $sum_(T_(l i)!=0) exp(alpha_i-omega_l)$ by counting entries. Empty matrices and zero matrices give zero.

#lem([Evaluating the integrand],key:"ordinary-Z")[
  For $T$ of rank $r$, let $s_k$ be the largest total score of a nonzero minor of order $k$, counting column scores $alpha_i$ and row scores $-omega_l$, with $s_0=0$. Then
  $ Z(T;alpha,omega)=sum_(k=1)^r exp(s_k-s_(k-1)). $
  The logarithm is convex in all heights when $T!=0$.
]

#proof[
  Pivot at a nonzero entry $T_(l i)$ with $alpha_i$ largest among columns having any nonzero entry and $omega_l$ smallest among the nonzero rows in that column. Clear the column by the use of row $l$ and the row by the use of column $i$. Whenever an operation affects a retained row in $T_(u,v)$ the row used is also retained. The corresponding property holds for the columns. Thus the ranks of all the threshold submatrices are unchanged. The operations and their inverses also preserve every $s_k$ by expansion of minors, as in #xr("weighted-minors").

  Continue on the remaining rectangle. The result is a matching. Each matched entry contributes $exp(alpha_i-omega_l)$ to the integral and the $k$ largest matched scores add to $s_k$. This proves the formula over any field and shows that the successive differences of $s_k$ are decreasing. In particular
  $ log Z=max_p (H(p)+sum_(k=1)^r (p_k-p_(k+1))s_k), $
  where $p_1>=dots>=p_r>=p_(r+1)=0$ and $sum_(k=1)^r p_k=1$. Indeed the maximizing law for the successive differences is decreasing. Each $s_k$ is a maximum of linear functions, so this proves convexity.
]

For labels $a_i=(xi_i,c_i)$ and $d_l=(zeta_l,f_l)$ in $E times RR$ let
$ alpha_i (z)=c_i+⟨xi_i,z⟩, quad omega_l (z)=f_l+⟨zeta_l,z⟩. $
Let $gamma$ be standard Gaussian measure on the Euclidean space $E$, including the point mass for $E=0$.

#thm([Uniqueness on a Euclidean family],key:"gaussian-rank")[
  There is exactly one Euclidean family of matrix ranks over $F$ with the prescribed Euclidean space. For every labeled matrix it satisfies
  $ N_d^a (T)=integral_E Z(T;alpha(z),omega(z)) dif gamma(z). $
]

#proof(what:[Existence])[
  Use the integral on the right. It converges by the entry bound and Gaussian moments. At fixed $z,u,v$, an allowed column substitution sends the retained inputs to retained inputs, and an allowed row substitution on the retained outputs only uses retained outputs. Ordinary rank gives both inequalities and both block rules. Hence they hold on integration. The height rule follows by translating $u,v$. For a scalar take the expectation of $exp(c-f+⟨xi-zeta,z⟩)$ to obtain #xr("euclidean-labels"). Positivity follows on any nonzero entry by restriction. Finally log convexity follows from #xr("ordinary-Z") pointwise and Hölder's inequality under the Gaussian integral.
]

The rest of the chapter proves uniqueness. The difficulty lies in arbitrary row labels. We will first understand a common target condition, then compare its directional projections with those obtained by omitting some of the conditions.

== A finite grid of heights <sec-rank-grid>

Start with any Euclidean family. In its relative realization, choose a bottom $B$ satisfying the integral hypothesis #link(<bottom-law>)[of the preceding chapter], with measure $nu_B$. For the moment we have verified this hypothesis only for $K(0,0)$. In a quotient by $B$ use
$ W_B (t)=A_B (0,t) slash B, quad L_B (a)=A_B (a) slash B. $
All subspaces of the quotient used below are distinguished in finite intervals. We write $mu_B$ for dimension there. We will also use the letter $R$ for a cut after passage to the quotient, indicating the bottom by a superscript.

#lem([A finite partition],key:"rank-cells")[
  Fix $C$ and finitely many affine half-space tests on $E$. They partition $E$ into cells $D$ according to their answers, counting equality on the closed side. There is a corresponding direct sum decomposition of $W_B (C)$ by subspaces $W_B (C;D)$. Every $W_B (t)$ for $t<=C$ splits under this same decomposition, with summands
  $ W_B (t;D)=W_B (t) and W_B (C;D), quad
    mu_B (W_B (t;D))=e^t nu_B (D). $
]

#proof[
  Use #xr("projector-law") with base $(0,C)$. By #xr("localize-ray") the intersection of each closed cut with $W_B (t)$ is its cut at base $(0,t)$. The same holds for the strict opposite by monotone continuity. These two intersections span $W_B (t)$, so each projection preserves this subspace and restricts to its corresponding projection. Take the simultaneous decomposition and apply #xr("projector-law") again, with mass $e^t M_B (0)$.
]

Take a finite grid $G$ of real heights with largest point $C$. Approximate $L_B (a_i)$ by
$ L_(i,G)= ⋁_(t in G) R_(xi_i)^B (t-c_i;(0,t)). $
This lies in $W_B (C)$. Use the tests $alpha_i (z)>=t$ for all $i,t$. Write $h_i (D)$ for the largest grid point satisfying this test on the cell $D$, or $-infinity$ if there is none. Set $W_B (-infinity;D)=0$.

#prop([The space on one cell],key:"rank-cell-height")[
  In the decomposition of #xr("rank-cells") the approximating space $L_(i,G)$ is the direct sum of $W_B (h_i (D);D)$ over the cells. For nested grids exhausting the dyadic rationals these approximations increase to $L_B (a_i)$ in dimension distance. In particular
  $ mu_B (⋁_i L_B (a_i))=integral_E max_i exp(alpha_i (z)) dif nu_B (z) $
  for any nonempty finite list of labels.
]

#proof[
  The cut in the term at height $t$ is precisely the sum of the cells of $W_B (t)$ with $alpha_i (z)>=t$. On each cell the retained height spaces are nested. This proves the decomposition. By #xr("ray-reconstruct") the join over all real $t$ gives the desired limit. For each $t$ take dyadic heights $t'<=t$ tending to it. Their terms contain $R_(xi_i)^B (t-c_i;(0,t'))$. These latter spaces increase to the term at $t$ by #xr("localize-ray") and height scaling. Thus the dyadic join suffices. Finally the finite join on a cell has height $max_i h_i (D)$, so the formula follows by monotone convergence.
]
== Changing the target <sec-compare-bottom>

#prop([Measure of a finite meet],key:"target-measure")[
  The integral hypothesis holds for every bottom $B=⋂_(l in J) K(d_l)$, with
  $ dif nu_B (z)=max_(l in J) exp(-omega_l (z)) dif gamma(z). $
]

#proof[
  Compute $M_B (xi)=r(S(xi,0),B)$. This is the rank of a column of ones. By #xr("dual-rank") it is the rank of a row of ones in the dual family, with target $(xi,0)$ and inputs $(zeta_l,-f_l)$. By #xr("label-translation") subtract $xi$ from every vector. The bottom in the dual is now its ordinary bottom, where #xr("rank-cell-height") applies with Gaussian measure. The result is
  $ integral_E max_l exp(-f_l+⟨zeta_l-xi,z⟩) dif gamma(z). $
  Change $z$ to $-z$ and factor out $exp(⟨xi,z⟩)$. This proves the assertion. The measure has all exponential moments by bounding the maximum by a sum.
]

#lem([Compatibility of projections],key:"cell-map")[
  Let $B<=B'$ be two bottoms. The quotient map $W_B (t) -> W_(B') (t)$ is surjective and sends $W_B (t;D)$ onto $W_(B') (t;D)$ for any cell of the same tests. In particular its kernel splits into the kernels on the cells.
]

#proof[
  Surjectivity holds since the source at height $t$ is the same before taking either quotient. Each term of a ray meet maps into the corresponding term for the new bottom. Thus the image of a closed cut is contained in the corresponding cut, by order. The image of a strict opposite has the same containment, using its increasing approximations and continuity of images in dimension distance. These two containments imply that the map intertwines projections, since the two subspaces are complementary on both sides. It therefore intertwines products of the commuting projections. Now use surjectivity. This argument requires no general preservation of intersections by a quotient map.
]

For $B=⋂_l K(d_l)$ use among the tests all comparisons of the functions $omega_l$ with one another. On a given cell $D$ of $W_B (C)$ let $J_l$ be the part killed on projection to the single bottom $K(d_l)$, that is,
$ J_l=W_B (C;D) and (K(d_l) slash B). $

#cor([An order on the target conditions],key:"target-order")[
  If $omega_l<=omega_k$ on $D$, then $J_l<=J_k$. For $t<=C$,
  $ r(W_B (t;D),J_l)=e^t integral_D exp(-omega_l (z)) dif gamma(z), $
  with relative dimension in the cell.
]

#proof[
  For a single target apply #xr("cell-map"), #xr("target-measure") and rank-nullity. For two targets use $K(d_l) and K(d_k)$ instead. Its kernel on the cell is $J_l and J_k$. The maximum of the two densities on $D$ is the first one. Taking $t=C$ gives the same codimension for $J_l and J_k$ as for $J_l$, proving the inclusion by strictness.
]

== Computing on the cells <sec-proof-gaussian-rank>

#proof(what:[Uniqueness in #xr("gaussian-rank")])[
  We may assume $T$ has a nonzero entry. Use $B=⋂_l K(d_l)$. By #xr("relative-representation") we want the dimension of the image of $T$ on the product of $L_B (a_i)$, measured modulo the target spaces $K(d_l) slash B$ in their respective rows. In fact adding $B$ to all inputs changes the image by elements ignored by every row.

  First use the grid approximations $L_(i,G)$ in $W_B (C)$. Take the common partition by all the grid tests on the columns and all order comparisons on the rows. In $W_B (C)$ even the target conditions split into their parts on the cells by #xr("cell-map"). A scalar matrix respects this decomposition. The desired dimension for the grid is thus the sum of the corresponding relative dimensions computed separately on each cell. Dimension adds here by modularity for the internal direct sums.

  Fix a cell $D$. The input subspaces form a chain by their grid heights $h_i (D)$. Discard the zero inputs of height $-infinity$. The target subspaces are ordered by the $omega_l$ on this cell by #xr("target-order"). Perform the pivot algorithm of #xr("ordinary-Z") in these two orders. Adding a multiple of the pivot row to another affected row preserves the product of target spaces, since the pivot target is contained in the other. Adding a multiple of the pivot column to another affected column preserves the product of allowed inputs under the corresponding substitution, since the other input is contained in the pivot input. The inverse operations have the same properties. Hence every pivot operation preserves relative dimension. Ties in the orders can be resolved in advance on the cell.

  At the resulting matching, the relative dimension on this cell is the sum over matched pairs $(l,i)$ of
  $ integral_D exp(h_i (D)-omega_l (z)) dif gamma(z) $
  by #xr("target-order"). By #xr("ordinary-Z") the sum is the integral over $D$ of $Z(T;h(D),omega(z))$ with the discarded columns omitted. This proves the formula on the grid.

  Let the grids increase through the dyadic rationals. The subspaces converge by #xr("rank-cell-height") and all relative dimensions converge by contraction of images and the triangle bounds. On the integral side the grid heights increase to $alpha_i (z)$ at every $z$. The corresponding submatrix ranks in the double integral for $Z$ increase to the desired ranks for almost every $u,v$. The exceptional equality thresholds have Lebesgue measure zero. Monotone convergence proves the theorem.
]

#cor([Independence of auxiliary choices],key:"gaussian-apartment")[
  On a lattice satisfying #xr("entropy-psd"), the width-one strip rank of any labeled matrix can be calculated using a single standard normal coordinate for each join-irreducible. Its answer is independent of the spectral plane and the limiting ultrafilter.
]

#proof[
  Apply #xr("ideal-extension") and #xr("gaussian-rank"). In the coordinates of the lattice, the random part of a column score is $sum_P sqrt(e_P) xi_P Z_P$ for independent standard real normals $Z_P$. Use the very same normals on the rows.
]

#source[The hypotheses on the matrix rank are exactly the three Euclidean properties and the labeled rank rules of #xr("euclidean-labels"). The row of two ones with a plain target specializes to the maximum formula in Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=102")[_An arithmetic system of measured subspaces_], Proposition 5.14. The argument here uses signed cuts, the opposite family and the compatible projections of #xr("cell-map") to identify the full matrix rank.]

#problems[
#exercise([A determinant costs one pivot])[
  For $T=mat(1,1;1,-1)$, determine the change in $Z$ on reducing modulo two. Express it in terms of the lesser of the two column heights and the larger of the row heights. Then give the change in the Gaussian integral.
]
#exercise([Reflection])[
  Exchange the two lists on transposing a matrix and negate the heights. Show directly in the integral formula that the rank is unchanged. Which change of variable on $E$ is needed?
]
]
