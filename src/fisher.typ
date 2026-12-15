#import "style.typ": *

= Positivity, entropy and Fisher information <ch-fisher>

#intro[On rational probabilities, positivity leaves one ray of costs. On probabilities involving real parameters there is room for an additional term. We classify it. The answer is the Fisher metric applied to the differentials of the probabilities. Neither continuity nor measurability of the original rule is assumed.]

== The positive cone <sec-classify>

Fix a subfield $K subset.eq RR$ and the given embedding into $RR$. Use this embedding for every scalar action. Let
$ V_K=RR tensor_K Omega^1_(K slash QQ), quad dx a=1 tensor dif a in V_K. $
For a probability vector $a$ with entries in $K$ put
$ H(a)=-sum_(a_i>0) a_i log a_i, quad
  g(a)=sum_(a_i>0) frac(dx a_i tensor dx a_i,a_i). $
Here $g(a)$ is a symmetric tensor in $V_K tensor_RR V_K$. It is the algebraic version of the Fisher information tensor. The term for a zero entry is defined to be zero. Throughout the chapter _positive_ for a rule means nonnegative on such probability vectors.

#thm([Classification of positive rules],key:"fisher-classification")[
  Each positive real cost rule on the probabilities of $K$ has a unique expression
  $ E(a) = c H(a)+sum_(a_i>0) frac(B(dx a_i,dx a_i),a_i). $
  Here $c>=0$ and $B$ is a positive semidefinite symmetric real bilinear form on $V_K$. Conversely every pair $(c,B)$ gives such a rule. Its signed extension is given by the same formula summing over nonzero entries and replacing $log a_i$ by $log abs(a_i)$.
]

In a number field with a chosen real embedding, $V_K=0$. Thus there is only Shannon entropy up to normalization. Over $QQ(t) subset RR$ with $t$ transcendental, the space is one-dimensional. The second term on a binary choice is a nonnegative multiple of $a'(t)^2 slash (a(t)(1-a(t)))$. Two algebraically independent parameters already permit a nontrivial mixed term.

#proof(what:[Sufficiency])[
  Shannon entropy satisfies the chain rule because logarithms add under products. For the second term use
  $ dx (a_i b_(i j))=b_(i j) dx a_i+a_i dx b_(i j). $
  In the sum over $j$ the first square contributes $B(dx a_i,dx a_i) slash a_i$ because the $b_(i j)$ sum to one. The mixed term vanishes because $sum_j dx b_(i j)=0$. The second squares give $a_i$ times the inner cost. This also works for signed choices. Entries with value zero have differential zero, and an entire zero branch has zero contribution. Symmetry and the selector condition are immediate.
]

The proof of necessity has three parts. Repetition of the experiment removes the Shannon term. Concavity on a real scalar extension forces a quadratic function on each line. Multiplication then makes the quadratic form factor through differentials.

== Separating off Shannon entropy <sec-type>

Let $c=E(U_2) slash log 2$. The value on rational laws is $c H$ by #xr("positive-extension") and #xr("padding"). We need to know that the remaining rule is still positive.

#lem([The type bound],key:"type-bound")[
  For every probability vector with entries in $K$ we have $E(a)>=c H(a)$.
]

#proof[
  Discard zero entries by the selector rule. Repeat the experiment $n$ times independently. Its cost is $n E(a)$. Partition the words of length $n$ by their type, the vector $nu$ of counts of the $k$ letters. All $M_nu$ words of one type have equal probability. With $r_nu$ the mass of that type, the chain rules for $E$ and $H$ give
  $ n E(a)&=E(r)+c sum_nu r_nu log M_nu, \
    n H(a)&=H(r)+sum_nu r_nu log M_nu. $
  There are at most $(n+1)^k$ types. Jensen's inequality for the logarithm gives $H(r)<=k log(n+1)$. Use $E(r)>=0$, subtract $c$ times the second equality and divide by $n$. The error tends to zero.
]

Choose $ell$ as in #xr("positive-extension"). We have $ell(n)=E(U_n)=c log n$ for positive integers $n$. On $K_(>0)$ put
$ f(x)=x(ell(x)-c log x). $
It vanishes on positive rationals. It is homogeneous under positive rational scaling and satisfies
$ f(x y)=x f(y)+y f(x), quad f(x+y)>=f(x)+f(y). $
Indeed the difference in the last inequality is $(x+y)$ times the residual cost of $(x,y) slash (x+y)$. In particular $f$ is concave for rational convex combinations.

== A real algebra attached to the embedding <sec-real-algebra>

Put $A=RR tensor_QQ K$ and let $tau:A arrow.r RR$ be multiplication of the factors using the given embedding. Write $frak(m)=ker tau$. The element $1 tensor x$ will be written as $hat(x)$. The half-space
$ A^+ = braces(v in A:tau(v)>0) $
is closed under multiplication. It is much larger than the set of positive elements of $K$. In particular it contains the whole affine space $1+frak(m)$.

#lem([Extension by concavity],key:"extend-concave")[
  There is a unique real homogeneous, concave extension $F:A^+ arrow.r RR$ of $f$ that is continuous on every finite-dimensional slice. It satisfies
  $ F(v w)=tau(v) F(w)+tau(w) F(v). $
]

#proof[
  Work first in the real span of the images of a finite-dimensional $QQ$-subspace of $K$. Use a rational basis to identify that span with $RR^d$. On rational points of its open half-space, $f$ is rationally concave. Take a closed cube with rational center and rational radius contained in the half-space. On its rational points, $f$ is bounded below by the minimum of its values on the vertices. Reflection in the center gives an upper bound using the value at the center.

  On the concentric cube of half the radius $r$ of the original cube, these bounds imply a Lipschitz estimate. For distinct rational points $u,v$ there, extend the segment from $u$ through $v$ by the rational multiple $r slash (2 norm(v-u)_infinity)$ of $v-u$. The endpoint is still in the original cube. Concavity bounds $f(u)-f(v)$ by $2 norm(v-u)_infinity slash r$ times the oscillation bound on that cube. Reverse the points for the other bound. These smaller cubes cover the half-space. Thus $f$ has a unique continuous extension there.

  Such extensions are compatible on enlarging the rational subspace, by density on the smaller one. Any finite set of vectors in $A$ uses only finitely many elements of $K$ in its tensor expressions. This constructs $F$ and proves the required continuity. Concavity and homogeneity pass by density. For the product identity include in a common finite-dimensional space the input spaces and the span of all their products, and take limits of rational points.
]

Here is a short proof of the number field case alone. If $K$ is a number field, $A$ is a product of real and complex fields. Let $e$ be the idempotent of the specified real factor. Then $tau(e)=1$ and $v e=tau(v)e$. Apply the product identity to $v e$ and homogeneity to $tau(v)e$. Subtracting gives $F(v)=0$. This proof needs no analysis on the transcendental part.

== Why only a quadratic term remains <sec-quadratic>

We isolate the real-variable argument. Its hypotheses involve only ordinary concavity and the elementary symmetric functions of two variables.

#lem([A concavity lemma],key:"quadratic-lemma")[
  Let $g:RR arrow.r RR$ and $h:RR^2 arrow.r RR$ be finite continuous concave functions satisfying
  $ h(s+t,s t)=g(s)+g(t) quad (s,t in RR). $
  Then $g$ is a polynomial of degree at most two.
]

#proof[
  First suppose $g$ is smooth. At $s!=t$ the map $Phi(s,t)=(s+t,s t)$ is locally invertible, so the identity makes $h$ smooth near its image. Write the coordinates of $h$ as $u,v$. Differentiating once and subtracting gives
  $ h_v = frac(g'(s)-g'(t),t-s). $
  The Hessian of $h$, evaluated on the vectors $(1,t)$ and $(1,s)$, has diagonal entries $g''(s)$ and $g''(t)$. Its off-diagonal entry is $-h_v$, by differentiating the identity once in each variable. Negative semidefiniteness and $a=-g''>=0$ give
  $ (frac(1,t-s) integral_s^t a(x) dif x)^2 <= a(s) a(t). $

  If $a$ vanishes at one point, the integral inequality forces it to vanish everywhere. Otherwise take $s=x-r$, $t=x+r$. The mean is $a(x)+r^2 a''(x) slash 6+o(r^2)$. The right side is $a^2+r^2 (a a''-(a')^2)+o(r^2)$, evaluated at $x$. It follows that $2a a''>=3(a')^2$, or $(a^(-1 slash 2))''<=0$. A positive concave function on the whole real line is constant, since a nonzero secant slope would force it to become negative in one direction. Thus $g''$ is constant.

  For the general case choose nonnegative smooth mollifiers $rho_epsilon$ of integral one supported on $[-epsilon,epsilon]$. Smooth the pair by
  $ g_epsilon (t)&=integral_RR g(t+w)rho_epsilon (w) dif w, \
    h_epsilon (u,v)&=integral_RR h(u+2w,v+u w+w^2)rho_epsilon (w) dif w. $
  For fixed $w$ the second substitution is affine in $u,v$, hence preserves concavity. The two substitutions together correspond to replacing both $s,t$ by $s+w,t+w$, so the identity persists. Only $g_epsilon$ needs to be smooth at the outset. The first argument proves it is quadratic or of lower degree. These polynomials converge pointwise to $g$. Interpolating at three fixed distinct points proves the assertion.
]
Set $G(u)=F(1+u)$ on $frak(m)$. The product identity takes the especially simple form
$ G(u+v+u v)=G(u)+G(v). $
It holds even for $1+u$ or $1+v$ a zero divisor. The fact that $G$ is defined and concave everywhere on this vector space will now be essential.

#proof(what:[Necessity in #xr("fisher-classification")])[
  Fix $u in frak(m)$. Take $g(t)=G(t u)$ and $h(c,d)=G(c u+d u^2)$. These satisfy #xr("quadratic-lemma") because
  $ (1+s u)(1+t u)=1+(s+t)u+s t u^2. $
  Since $G(0)=0$, we obtain
  $ G(t u)=t L(u)-1/2 t^2 Q(u), quad Q(u)>=0. $
  The coefficient $L$ is real linear. Indeed the formula gives homogeneity for every real scalar. Apply concavity at $2t u,2t v$, divide by $t>0$ and send $t$ to zero. This gives superadditivity, and oddness gives the reverse inequality.

  Now use $G(t u)+G(-t u)=G(-t^2 u^2)$. Comparison of the coefficients gives
  $ Q(u)=L(u^2), quad Q(u^2)=0. $
  The form $B_0 (u,v)=L(u v) slash 2$ is symmetric bilinear and positive semidefinite. Cauchy–Schwarz makes every $u^2$ orthogonal to every vector. By polarization $B_0$ vanishes on $frak(m)^2 times frak(m)$ and hence descends to a form $B$ on $frak(m) slash frak(m)^2$.

  This quotient is canonically $V_K$. The map $x |-> hat(x)-x dot 1$ modulo $frak(m)^2$ is a derivation and its values span the quotient. Conversely, for a derivation $D$ of $K$ into a real vector space the prescription $r tensor x |-> r D(x)$ on $A$ satisfies the product rule relative to $tau$. It kills $frak(m)^2$ and gives the inverse universal property on restriction to $frak(m)$. Thus $dx x$ is represented by $hat(x)-x dot 1$.

  For $x!=0$ let $u_x=hat(x) slash x-1$. By homogeneity, $ell(x)-c log abs(x)=G(u_x)$. This also holds for $x<0$ because $ell(-1)=0$ and $u_(-x)=u_x$. In a choice $a$ we have $sum_(a_i!=0) a_i u_(a_i)=0$, so the linear terms cancel. The class of $u_x$ is $dx x slash x$. Substitution into $-sum a_i ell(a_i)$ leaves precisely the correction in #xr("fisher-classification").
]

#proof(what:[Uniqueness])[
  A fair bit determines $c$. For $0<x<1$ in $K$ the residual cost of the binary distribution is
  $ E(x,1-x)-c H(x,1-x)=frac(B(dx x,dx x),x(1-x)). $
  Any $y in K$ can be moved into this interval by rational translation and nonzero rational scaling. Thus all $B(dx y,dx y)$ are determined. Polarize using $dx (y+z)=dx y+dx z$ and use the fact that the differentials span $V_K$.
]

== Where equality holds <sec-shannon-field>

For a normalized rule with $c=1$ let $K_E$ be the set of elements $x in K$ for which $B(dx x,dx x)=0$. Its intersection with $[0,1]$ is precisely the set where the binary cost agrees with Shannon entropy. On an arbitrary probability vector equality holds if and only if all entries belong to $K_E$.

#thm([Fields of equality],key:"shannon-field")[
  The fields $K_E$ are exactly the intermediate fields $F$ relatively algebraically closed in $K$. Their intersection is the relative algebraic closure of $QQ$ in $K$.
]

#proof[
  By positive semidefiniteness $K_E$ is the kernel of the derivation from $K$ to $V_K slash "rad"(B)$. The product and inverse rules make it a field. If $x$ is algebraic over this field, differentiate its minimal polynomial. Its derivative at $x$ is nonzero by separability, so the class of $dx x$ vanishes as well.

  Conversely, give $RR tensor_K Omega^1_(K slash F)$ a positive definite real inner product, for instance by choosing an algebraic basis and making it orthonormal. Pull it back to $V_K$. The differential of $x$ relative to $F$ vanishes precisely when $x$ is algebraic over $F$. Indeed a transcendental $x$ can be included in a transcendence basis, and the partial derivative taking it to one extends over the remaining separable algebraic extension. Extending scalars to $RR$ is faithful. This realizes every indicated $F$, including the relative algebraic closure of $QQ$.
]

#rem([The binary formulation],key:"binary-information")[
  Suppose $b:[0,1] sect K arrow.r RR$ is nonnegative, $b(0)=b(1)$, $b(1 slash 2)=1$, and for $x,y<1$, $x,y>=0$ and $x+y<=1$ it satisfies
  $ b(x)+(1-x)b(y slash (1-x))
    = b(y)+(1-y)b(x slash (1-y)). $
  Putting $y=0$ gives $b(0)=0$, and $y=1-x$ gives symmetry. This equation on normalized triples, combined with symmetry, is exactly the cocycle identity for $C(u,v)=(u+v)b(u slash (u+v))$ on nonnegative inputs. Define $C(0,0)=0$. Merging entries gives a rule by #xr("positive-extension") and its proof. Its values are nonnegative sums of merge costs, so the classification applies with $c=1 slash log 2$. This is the usual normalization in bits.
]

#source[The rational rigidity, the lower bound by Shannon entropy and nonclassical examples using a single derivation have a history in the literature on information functions. See #link("https://ac.inf.elte.hu/Vol_041_2013/125_41.pdf#page=2")[Maksa, p. 126], and #link("https://www.jams.jp/scm/contents/e-2008-6/2008-57.pdf")[Gselmann and Maksa, _The Shannon field of non-negative information functions_], especially §§2–3. The proofs here proceed by concavity on $RR tensor_QQ K$. They are independent of the arithmetic archive.]

== What selects Shannon entropy on all real laws? <sec-subadditive>

The field-theoretic corrections can be highly discontinuous in the usual topology. A probability-theoretic condition already excludes them.

#cor([Subadditivity suffices],key:"subadditive-rigidity")[
  For a positive rule the following conditions are equivalent.
  + The rule is a nonnegative multiple of Shannon entropy.
  + The binary cost is bounded above on some nonempty open subinterval of $(0,1)$.
  + The joint cost of two fair bits, with any coupling having entries in $K$, is at most the sum of their costs.
]

#proof[
  The first condition gives the other two by the maximum entropy bound for laws on two and four letters. If $B!=0$, choose $x in K$ with $B(dx x,dx x)>0$. For each integer $n>=1$ choose a rational $q_n$ with $t_n=n x-q_n$ in the given interval. The residual binary cost is
  $ frac(n^2 B(dx x,dx x), t_n (1-t_n)) >= 4 n^2 B(dx x,dx x). $
  This excludes boundedness. For the third condition take the coupling
  $ 1/2 mat(t_n,1-t_n;1-t_n,t_n). $
  The marginals are fair. The chain rule gives joint cost $E(U_2)+E(t_n,1-t_n)$, which is unbounded, a contradiction.
]

#ex([A score on a parameter field])[
  Let $t in (0,1)$ be transcendental and $K=QQ(t)$. A derivation of $K$ with $D(t)=1$ is ordinary differentiation of rational functions at the specified parameter. The rule $sum_i (D a_i)^2 slash a_i$ has value $1 slash (t(1-t))$ on the binary family. It vanishes on every rational law. A rule on one algebraic field cannot detect such a parameter.
]

== The ordered quotient of the conormal <sec-cost-quotient>

Let $W_K=RR tensor_K Krel(K)$ and let $P$ be the convex cone generated by the classes of probability vectors. The signed entropy and tensor rules induce a linear map
$ Phi: W_K arrow.r RR ⊕ Sym^2 V_K, quad
  eta_K (a) |-> (H(a),g(a)). $
We identify the symmetric square with symmetric tensors over $RR$. Denote by $S_+$ the cone of finite sums of tensors $v tensor v$. Use the weak topology for the full algebraic dual on $W_K$.

#prop([Positive functionals see exactly two components],key:"ordered-conormal")[
  The map $Phi$ is surjective. The closure of $P$ is $Phi^(-1)(POS times S_+)$. Thus the common kernel of all positive linear functionals on $W_K$ is exactly $ker Phi$.
]

#proof[
  Uniform laws supply the first summand. Binary laws, rational translation and scaling, and polarization supply every tensor $dx x tensor dx y+dx y tensor dx x$ after subtracting the first component. This proves surjectivity.

  By #xr("fisher-classification") the dual cone consists exactly of the functionals factored through $Phi$ with nonnegative scalar coefficient and positive semidefinite bilinear part. A symmetric tensor belongs to $S_+$ if and only if every such bilinear form is nonnegative on it. Indeed restrict to a finite-dimensional span of its factors, diagonalize, and extend any detecting functional on that span to the entire vector space. The separation theorem for convex cones now proves the closure statement. Its lineality space, the intersection with its negative, is $ker Phi$.
]
== On a smooth parameter space <sec-chentsov>

There are two uses of a differential in this discussion. The symbol $dx x$ above is an algebraic differential relative to $QQ$. In a smooth statistical model the variable is a probability law depending on parameters. If $a_i$ are positive functions on a smooth manifold $M$ with sum one, the real symmetric tensor
$ g_M (a)=sum_i frac(dif a_i tensor dif a_i,a_i) $
is the pullback of a Riemannian metric on the open simplex. It may be degenerate on $M$. Its algebraic and smooth forms are related by the universal property of differentials. For rational functions of algebraically independent parameters, evaluating algebraic differentials on a parameter velocity gives exactly the directional derivatives of those functions.

#prop([The Fisher metric],key:"fisher-smooth")[
  The tensor $g_M$ pulls back naturally, obeys the same chain rule as a cost, and decreases under a fixed stochastic channel. The map $a |-> (2 sqrt(a_i))_i$ identifies the open simplex with the positive region of the sphere of radius two, with its induced metric.
]

#proof[
  Naturality is the differential chain rule for maps of manifolds, and the calculation of #xr("fisher-classification") proves the substitution identity. For a channel $(P_(i j))$ and a tangent vector $(v_i)$, Cauchy–Schwarz gives
  $ frac((sum_i P_(i j) v_i)^2,sum_i P_(i j) a_i)
    <= sum_i P_(i j) frac(v_i^2,a_i). $
  Ignore identically zero output columns and sum on $j$. Finally the differential of $2 sqrt(a_i)$ is $dif a_i slash sqrt(a_i)$, proving the isometry.
]

#thm([Uniqueness under splitting],key:"fisher-unique")[
  Suppose every open simplex carries a continuous symmetric positive semidefinite form on its tangent bundle. Assume invariance under permutations and under splitting an outcome into suboutcomes in fixed positive proportions, meaning that pullback along each splitting recovers the original form. Then the family is one constant multiple of the Fisher metric.
]

#proof[
  At the uniform law on $n>=2$ letters a permutation-invariant form on $sum v_i=0$ is $c_n sum v_i^2$. Indeed extend it by zero on the constant line. The matrix then has constant diagonal and constant off-diagonal entries. Splitting every letter into $k$ equal parts gives $c_n=c_(n k) slash k$. Common multiples show $c_n=c n$ for a single $c>=0$.

  For a rational law $a_i=m_i slash N$, split each letter into $m_i$ equal parts. The resulting form is $c N sum_i m_i (v_i slash m_i)^2=c sum_i v_i^2 slash a_i$. Rational laws are dense, and continuity finishes the proof. The tangent space of the one-letter simplex is zero.
]

This is the finite-simplex argument for Čencov's theorem. See the discussion of congruent embeddings in #link("https://arxiv.org/abs/1404.0198")[Montúfar, Rauh and Ay]. On a fixed field the freedom in #xr("fisher-classification") concerns the form used to contract the algebraic differentials. On a smooth simplex the preceding uniqueness concerns the metric on variations of the probabilities themselves.

#problems[

#exercise([Second logarithmic derivative])[
  Let $D:K arrow.r K$ be an ordinary derivation. Check that $ell(x)=D^2 (x) slash x-(D(x) slash x)^2$ is a homomorphism on $K^times$. Show that its cost is $sum_i (D a_i)^2 slash a_i$, omitting zeros. Why does it suffice to take sums of these examples in finite transcendence degree if real linear combinations of the partial derivatives are allowed as velocities?
]

#exercise([A field of equality])[
  For algebraically independent $s,t$ over $QQ$, use the derivation $partial slash partial t$ on $K=QQ(s,t)$. Determine its field of equality and compare the cases of one and two independent derivations.
]

#exercise([Binary observations])[
  Show that the spherical distance between binary laws $(x,1-x)$ and $(y,1-y)$ in the Fisher metric is $2 abs(arcsin sqrt(x)-arcsin sqrt(y))$. Explain why this differs from the distance between two observations with given marginals on the same sample space.
]

#exercise([Fisher information lost in a channel])[
  Characterize equality in the channel inequality of #xr("fisher-smooth") in terms of the score $v_i slash a_i$ on the support of every output column. Deduce a criterion for preserving the metric on a specified tangent subspace.
]

#exercise([Cone and closure])[
  Show that every nonzero generator of the positive cone in #xr("ordered-conormal") has strictly positive Shannon component. Construct a sequence of positive multiples of binary classes whose images under $Phi$ tend to $(0,dx x tensor dx x)$ for a transcendental $x$. Explain where the closure is needed.
]
]
