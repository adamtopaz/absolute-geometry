#import "style.typ": *
#let oddP=math.op("P")
#let wt=math.op("wt")

= Where squares come from <ch-kernel>

#intro[The price of moving a letter is linear in distance. How can a theory of such operations distinguish a Euclidean norm from other norms? We build a polynomial family of tensors in which a low power of the parameter gives a small rank in one direction and a high power gives a small rank in another. The two ranks are controlled by counts of partitions. Their logarithms grow like square roots.]

== A family of alphabets <sec-odd-partitions>

Give the variable numbered $r>=0$ weight $w_r=2r+1$. For a multi-index $a$ of finite support set $wt(a)=sum_r w_r a_r$ and $abs(a)=sum_r a_r$. Consider the finite alphabet
$ oddP(m,l)=\{a:wt(a)=m, abs(a)=l\}. $

#lem([Quadratic scaling],key:"odd-growth")[
  There is $0<kappa<infinity$ such that $log abs(oddP(m,l))<=kappa sqrt(m)$ whenever the alphabet is nonempty. For each $0<kappa'<kappa$ there are fixed $m,l>0$ with
  $ log abs(oddP(k^2 m,k l))>=kappa' k sqrt(m) quad (k=1,2,...). $
]

#proof[
  Define $kappa$ by the supremum of the first quotient for $m>0$. Since $1+5=3+3$ it is positive. For $s>0$, the generating product for all these alphabets has logarithm
  $ log product_(r>=0) frac(1,1-exp(-s w_r))
    <= sum_(j>=1) frac(1,j(exp(s j)-1))
    <= frac(1,s) sum_(j>=1) frac(1,j^2). $
  The first bound allows every positive integer as a part. An alphabet of weight $m$ contributes $abs(oddP(m,l))exp(-s m)$ to the product. Taking $s=1 slash sqrt(m)$ proves finiteness.

  Choose a pair exceeding $kappa'$ in the quotient. Interleave $k$ independent letters, putting component $r$ of letter $i$ in slot $k r+i$, $0<=i<k$. Its contribution to the weight is $k m+(2i+1-k)l$. The corrections sum to zero. Interleaving is injective.
]

== A formal pairing <sec-odd-pairing>

Use an indeterminate $t$ and write
$ H_(r b)=[z^b] frac((1+z)^r,(1+t^2 z)^(r+1)). $
It is a polynomial in $t$ of degree at most $2b$. The identity
$ (1-t^2) sum_(r>=0) H_(r b) t^(w_r) H_(r d)
   = bold(1)_(b=d) t^(w_b) $
holds in $QQ[[t]]$. Indeed the bivariate generating series on the left is
$ frac(t(1-t^2),(1+t^2 z)(1+t^2 u)-t^2 (1+z)(1+u))
  = frac(t,1-t^2 z u). $
Everything we do with the identity to a given precision uses only finitely many terms.

Take two kinds of indices, $L_a$ and $R_b$, for nonnegative integers $a,b$. It suffices to retain the indices occurring in the chosen alphabets. Define two lists of linear forms on variables $X,Y$ by
$ A_r (X)&= X_(L_r)+(1-t^2) sum_b H_(r b) X_(R_b), \
  B_r (Y)&= Y_(L_r)+sum_d H_(r d) Y_(R_d). $
Missing variables are zero. By the identity, the bilinear form $K(X,Y)=sum_r t^(w_r) A_r (X) B_r (Y)$ has *polynomial* entries, given by the following blocks, with $X$ on rows and $Y$ on columns.
$ K=mat(
  bold(1)_(a=c)t^(w_a), t^(w_a) H_(a d);
  (1-t^2)t^(w_c) H_(c b), bold(1)_(b=d)t^(w_b)
). $

Use row weights $u(L_a)=w_a$, $u(R_b)=w_b+1$ and column weights $v(L_c)=w_c$, $v(R_d)=w_d-1$. The degree of each entry $K_(i j)$ is at most $u(i)+v(j)$. The *reflected* form reverses this interval of possible exponents, replacing each entry by
$ t^(u(i)+v(j)) K_(i j) (1 slash t). $
In the two diagonal blocks this leaves the entries unchanged. Let $J$ consist only of the two off-diagonal blocks of the reflected form, with zeros elsewhere.

#defn([A kernel with two copies],key:"double-form")[
  Give the variables superscripts $0,1$ for two independent copies. Put
  $ P &= K(X^0,Y^1)+K(X^1,Y^0) \
      &quad + J(X^0,Y^0)+J(X^1,Y^1). $
  Interchanging the $R$ variables of copies zero and one, both in $X$ and in $Y$, reflects every entry of $P$. Indeed an interaction between different kinds changes from $K$ to $J$ or back. An interaction within one kind is unchanged.
]

== A bound in two directions <sec-two-ranks>

Write $A=oddP(m,l)^2$, $B=oddP(m',l')^2$, and $D=4(m+m')$. Take $x,z in A$, $y,w in B$, each with components $0,1$. Define an array $U(t)$ indexed by $x,y,z,w$ as follows. Extract from $exp(P)$ the coefficient with these multi-indices.
#align(center)[
  #table(columns:5,inset:(x:10pt,y:3pt),stroke:none,
   table.hline(stroke:0.5pt+green),
   [],[$X^0$],[$Y^0$],[$X^1$],[$Y^1$],
   table.hline(stroke:0.35pt+rule),
   [$L$],[$x_0$],[$x_1$],[$z_1$],[$z_0$],
   [$R$],[$y_0$],[$y_1$],[$w_1$],[$w_0$],
   table.hline(stroke:0.5pt+green))
]
Multiply the coefficient by the product of the factorials of the *row* multiplicities, those in $X^0$ and $X^1$. In other words each occurrence with multiplicity $a$ in an $X$ variable contributes a factor $a!$. This normalization is invariant under interchange of the $R$ variables and is a product of one function of $x,y$ and one of $z,w$.

#thm([Two flattenings of one identity],key:"sim-ranks")[
  The polynomial $U(t)=sum_(j=0)^D U_j t^j$ satisfies
  $ U(1)_(x y z w) = bold(1)_(x=z) bold(1)_(y=w). $
  The ranks $r_j,s_j$ of $U_j$ across the cuts $x y | z w$ and $x w | z y$ obey
  $ r_j <= (D+1)^5 exp(kappa sqrt(2j)), \
    s_j <= (D+1)^5 exp(kappa sqrt(2(D-j))). $
]

#proof[
  Each monomial extracted has total available degree $D$. The two excesses of $l'$ from the row weights cancel the two deficits of $l'$ from the column weights. At $t=1$ the $R$-to-$L$ block vanishes in both $K$ and $J$. Since the row and column counts of type $R$ agree, the $L$-to-$R$ block cannot contribute either. This leaves the pairing of equal indices across the copies. Its exponential, with the factorial normalization, gives exactly the two equalities.

  For the first rank estimate, leave the two factors $exp(J(X^i,Y^i))$ separate. For $i=0,1$ expand
  $ exp(K(X^i,Y^(1-i)))
   = sum_a frac(t^(wt(a)),product_r (a_r !))
     product_r A_r (X^i)^(a_r) B_r (Y^(1-i))^(a_r). $
  For a choice of the two multi-indices $a,b$ with $wt(a)+wt(b)<=j$, all the remaining factors separate by copy. After extracting the indicated variable coefficients, the remaining coefficient of the parameter is a sum of at most $j+1$ products of a function of $x,y$ and a function of $z,w$. The two lengths and two weights take at most $(j+1)^4$ combinations. For each combination #xr("odd-growth") bounds the count of pairs by
  $ exp(kappa (sqrt(wt(a))+sqrt(wt(b))))<=exp(kappa sqrt(2j)). $
  This proves the first estimate.

  Write $tilde(y)=(y_1,y_0)$ and likewise for $w$. By #xr("double-form") and the total degree budget,
  $ U(t)_(x,tilde(w),z,tilde(y))=t^D U(1 slash t)_(x,y,z,w). $
  Thus the second flattening at $j$ has exactly the rank of the first at $D-j$.
]

It is the use of the same coefficient in both cuts which matters. Estimating the two ranks of the identity after summing over $j$ would lose this information.
#ex([The constant coefficient])[
  Take $m=m'=6$ and $l=l'=2$. The partition letters are $1+5$ and $3+3$, so both $A$ and $B$ have four elements. At $t=0$ the two cross-copy forms $K$ vanish. In the reflected off-diagonal blocks the coefficient of highest available degree in $H_(r b)$ is $(-1)^b binom(r+b,b)$. Thus the two remaining blocks in each copy have entries
  $ (-1)^d binom(a+d,d), quad (-1)^(b+1) binom(c+b,b). $
  Their submatrices on the symmetric powers prescribed by the two partitions are invertible. Indeed, ignoring signs, on rows $L$ to columns $R$, the coefficient of the target monomial in the product of the row forms is
  $ mat(7,3;6,4) $
  in the order $1+5,3+3$. For instance its first column is $1 dot 6+1 dot 1$ and $2 dot 1 dot 3$, so its determinant is $10$. The reverse block uses the same unsigned matrix. Hence $U_0$ has rank one in the first cut, as it factors by copy, and full rank sixteen in the second cut, as each copy pairs its two kinds by invertible matrices. At the other end of the coefficient range the ranks are reversed.
]

== A metric inequality <sec-eight-sites>

Place $x,y,z,w$ at $a,b,c,e$, respectively. Denote distance by juxtaposition within a subscript, as in $d_(a c)$. Introduce two other pairs $p,p'$ and $q,q'$. The first pair is to receive the two sides of the first cut and the second pair those of the other cut. Put
$ u &= 2d_(a c)-d_(a p)-d_(c p')-d_(a q)-d_(c q'), \
  v &= 2d_(b e)-d_(b p)-d_(e p')-d_(e q)-d_(b q'). $
Thus $u$ is twice the original length of the first wire less all distances spent relocating its ends. Define $u_+=max(0,u)$.

#thm([Eight locations],key:"eight-sites")[
  In any spectral space,
  $ u_+^2+v_+^2 <= 2(d_(p p')^2+d_(q q')^2). $
]

#proof[
  Let $X=log abs(A)$ and $Y=log abs(B)$. At $t=1$ the array is the product of the two wires so has value $X d_(a c)+Y d_(b e)$. By #xr("spectral-subset") some nonzero coefficient has at least this value less $O(log(D+1))$, where the implicit constant depends only on the positions. Move that coefficient to the first pair, so it becomes a matrix of rank $r_j$. Its new value is $d_(p p')log r_j$ by matrix reduction. Use #xr("wire-move") and repeat with the second pair for the same coefficient. Adding and using #xr("sim-ranks") gives
  $ X u+Y v
    &<= kappa (sqrt(2 j) d_(p p')+sqrt(2(D-j)) d_(q q')) + O(log(D+1)) \
    &<= kappa sqrt(2D) sqrt(d_(p p')^2+d_(q q')^2) + O(log(D+1)). $

  Given positive integers $h,k$, take the alphabet of #xr("odd-growth") with base weight $m_0$ and scale it by $n h,n k$ for the two kinds. Then $D=4m_0 n^2 (h^2+k^2)$, and
  $ frac(kappa',kappa) h <= frac(X,2 kappa n sqrt(m_0)) <= h $
  with the corresponding bounds for $Y$ and $k$. Divide the preceding inequality by $2 kappa n sqrt(m_0)$, let $n$ tend to infinity and then let $kappa'$ increase to $kappa$. Both coefficients are squeezed to their desired values, independently of the signs of $u,v$. This gives
  $ h u+k v<=sqrt(2(h^2+k^2)) sqrt(d_(p p')^2+d_(q q')^2). $
  Homogeneity and continuity extend this inequality to nonnegative real $h,k$. Substitute $h=u_+$ and $k=v_+$.
]

#cor([Rigidity of normed planes],key:"spectral-norm")[
  Suppose all finite configurations in some open subset of a seminormed plane satisfy #xr("eight-sites"). Then the seminorm $N$ satisfies the parallelogram law.
]

#proof[
  By translation and common scaling the inequality holds on the entire plane. Choose $s,t$ at which $N$ is differentiable. Such points are dense, since in the chart $x>0$ we have $N(x,y)=x N(1,y slash x)$ and a convex function of one variable is differentiable off a countable set. Use symmetry for $x<0$.

  Take opposite pairs
  $ (a,c)=(R s,-R s), quad (b,e)=(R t,-R t), \
    (p,p')=(s+t,-s-t), quad (q,q')=(s-t,-s+t). $
  The first difference $u$ equals
  $ 4 R N(s)-2N((R-1)s+t)-2N((R-1)s-t). $
  Since the opposite first derivatives cancel, this tends to $4N(s)$ as $R$ tends to infinity. The second tends to $4N(t)$. The inequality becomes
  $ 2N(s)^2+2N(t)^2<=N(s+t)^2+N(s-t)^2. $
  Use continuity, then substitute $s+t,s-t$ in this inequality to obtain its reverse. Polarization now gives a positive semidefinite quadratic form.
]

#source[The partition construction and the two rank estimates correspond to #raw("Q/M96161.v629579") and #raw("Q/M76212.w127987") in project 11. Compare #raw("w222408") and #raw("v088713") of the latter file, and Rodgers, #link("https://doi.org/10.5281/zenodo.25220760")[_An arithmetic system of measured subspaces_], §§3.4–3.5. We use an exponential generating function over the rationals, dualize the two coefficients to obtain #xr("eight-sites"), and test a norm at its differentiability points.]

#problems[
#exercise([Coefficient extraction])[
  In the construction of $U(t)$, take the coefficient of the $X$ variables first. Show that the row factorials remove every denominator and give the symmetric power of the matrix of $P$. Deduce integrality of all entries, including for repeated parts.
]
#exercise([A forbidden configuration])[
  Use #xr("eight-sites") to give eight explicit points which cannot be realized with their distances in a spectral space. Start with the supremum norm on $RR^2$ and the two coordinate vectors. How large does $R$ have to be?
]
]
