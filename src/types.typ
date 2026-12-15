#import "style.typ": *
#let LS=math.op("L")

= Weighting the letters of a tensor <ch-types>

#intro[A tensor can carry two quite different sorts of size. A finite alphabet has a cost because it takes work to share a letter. A filtration assigns a real number to each possible letter. How do these sizes combine? For the identity matrix the answer will be the logarithm of a partition function. We construct the same operation for any tensor, including ones for which a change of basis can involve arithmetic denominators.]

== Types and their error <sec-type-power>

Fix a finite nonempty list of legs $V$. We shall use the following hypotheses on a real value $q$ of nonzero rational tensors on these legs. Put $G=g(V)$, where $0<=g(S)<=G$ for $emptyset != S subset.eq V$.

- A local restriction by integer matrices can only decrease $q$.
- Products satisfy $q(T U)<=q(T)+q(U)$, with $q(T^n)=n q(T)$ for $n>=0$.
- A nonzero sum of $k$ nonzero terms costs at most the largest of their values plus $G log k$.
- For $m>=1$, one has $q(T Delta_S (m))=q(T)+g(S)log m$.

The main example is the spectral value $Phi$ of a placement of these legs in a plane. It permits rational restrictions and is additive on products. We shall also need the weaker hypotheses when we study reductions at a prime. In this chapter conclusions about a value always require a nonzero output. We omit zero terms in sums.

Give the letter $a$ at leg $v$ a real score $w_v (a)$. Write $w(x)=sum_v w_v (x_v)$ for the total on an entry. On products we add scores. In $T^n$, a *type* $tau$ prescribes at each leg the number $tau_(v a)$ of occurrences of each letter. These counts are separate at the different legs. Write $T_[tau]$ for the restriction to these words and $w dot tau$ for the sum of their scores over all legs and positions.

#defn([Weighted value],key:"weighted-value")[
  Use only types with $T_[tau]!=0$ and put
  $ M_n (T,w)=max_tau frac(q(T_[tau])+ w dot tau,n),
    quad q_w (T)=sup_(n>=1) M_n (T,w). $
  One can also group letters at each leg into classes of constant score and count the classes. Then $T_[tau]$ retains all words of that class type.
]

#prop([Finite approximation],key:"class-types")[
  For any of these counting rules, let $d$ be the sum of the numbers of classes. The resulting maxima satisfy
  $ M_n (T,w)<= q_w (T)<=M_n (T,w)+G d frac(log(n+1),n). $
  In particular $q_0 (T)=q(T)$. If $w'$ is a second system of scores,
  $ min_(x in supp T)(w'(x)-w(x)) <= q_(w') (T)-q_w (T)
    <= max_(x in supp T)(w'(x)-w(x)). $
]

#proof[
  Fix a counting rule. All maxima are bounded above by $q(T)+max_(x in supp T) w(x)$ by projection. A type of length $n$ can be repeated $r$ times. Within the type with counts $r tau$ project to the prescribed counts in every consecutive block of length $n$. The result is $(T_[tau])^r$. Hence $M_(r n)>=M_n$ and the supremum is the limit superior.

  Split a word of length $N$ into $l=floor(N slash n)$ such blocks and a shorter end. Each long block admits at most $(n+1)^d$ choices of type. For a fixed overall type, split the tensor into a sum according to all those choices and the type of the end. Every nonzero summand is a product. Its value plus score is at most $l n M_n + O_n (1)$ by product subadditivity. Taking the sum costs at most $(l+1) G d log(n+1)$. Divide by $N$ and let $N -> infinity$. This proves the bound relative to the supremum for this rule.

  A coarse type splits into polynomially many fine types of the same score, and every fine type is a projection of a coarse one. The two limits agree. With zero scores use one class per leg. For the difference estimate use fine types and choose a nonzero entry of each retained power. Its score difference is a sum of $n$ differences on the support.
]

Thus scores can be moved between legs as long as the total stays the same on the support. Adding a constant $c$ to that total increases the value by $c$. For $Phi$ one can also group legs at coincident locations. Indeed the joint counts refine the marginal counts by only polynomially many possibilities. The corresponding joint projections are legal at the common location.

== Restrictions and products <sec-type-rules>

In a local restriction call a pair $(x,y)$ contributing if $T(x)!=0$ and the product of the matrix entries from $x$ to $y$ is nonzero. Allow the entries to be polynomials in one variable $z$, with nonvanishing interpreted in the polynomial ring.

#thm([Filtered operations],key:"weighted-rules")[
  Let $U$ be the first nonzero coefficient of a polynomial restriction of $T$ by integral matrices. If $w'(y)<=w(x)$ for all contributing pairs, then $q_(w') (U)<=q_w (T)$. This includes constant matrices. Moreover,
  $ q_(w+w') (T U)&<=q_w (T)+q_(w') (U), \
    q_(w+0) (T Delta_S (m))&=q_w (T)+g(S)log m, \
    q_(w^((r))) (T^r)&=r q_w (T). $
  Here $w^((r))$ adds the scores in $r$ positions. For $Phi$ rational coefficients are allowed and the product inequality is an equality.
]

#proof[
  Suppose the first degree is $e$. In the $n$th power the coefficient at $n e$ is $U^n$. Fix an output type and split the input into types. Distribute degree $n e$ over the legs. Each choice gives a single ordinary integral restriction of one input type, since the coefficient matrix at each leg is integral. In a nonzero term the output score is at most the input score, by expanding one nonzero entry. The number of choices is polynomial in $n$, so the sum bound gives the assertion by #xr("class-types"). In particular this proves the unweighted rule for first coefficients directly from the other hypotheses.

  On powers of $T U$ prescribe the two marginal types at each leg. A marginal block is a product, and its score is the sum of the two scores. The joint types refine it at polynomial cost in either comparison, by projection and summation. Maximizing proves product subadditivity and equality for additive values. To treat the independent diagonal factor, use the unsplit zero class there and the diagonal law with $m^n$.

  Finally, in a word of $n$ letters from $T^r$ one can prescribe just the total counts in the $r n$ letters from $T$. Their scores are fixed. Joint types of the $r$-tuples refine these counts at polynomial cost, even when $r$ is large but fixed. Passing to the limit gives the power law.
]

#ex([A triangular matrix])[
  Suppose two legs of an array carry row and column block numbers $i,j$ in $\{1,...,r\}$ with $i<=j$ on the support. Give a row the factor $z^(r-i)$ and a column $z^j$. Degree $r$ retains exactly the diagonal blocks. As long as at least one survives, their union costs at most the original tensor. The scores on the letters can be arbitrary.
]
== Entropy with scores <sec-score-entropy>

For a nonempty list of real numbers $z=(z_j)$ put
$ LS_G (z)=max_p (sum_j p_j z_j+ G H(p))
  =cases(G log sum_j exp(z_j slash G) quad & G>0, max_j z_j quad & G=0). $
The maximum is over probability laws. For $G>0$ the maximizing probabilities are proportional to $exp(z_j slash G)$, as one sees by subtracting $G$ times the relative entropy from the value at this law.

#thm([Weighted sums and readings],key:"weighted-entropy")[
  For a common score system,
  $ q_w (sum_j T_j)<=LS_G ((q_w (T_j))_j). $
  For a spectral value $Phi$, suppose also that the index of the summand can be read at each leg in $A!=emptyset$. Then
  $ LS_(g(A)) ((Phi_w (T_j))_j)<=Phi_w (sum_j T_j). $
  In particular the upper bound is exact for direct sums. If a letter with $m$ possible values can be read at $A$, copying it to $B$ with zero extra score costs at most $(g(A union B)-g(A))log m$.
]

#proof[
  Fix a type of the $n$th power of the sum. Expand by words of summand indices and group the words by counts $n_j$. For each word the projected part is a restriction of the corresponding product to a fixed total score. Its unweighted value plus that score is at most $sum_j n_j q_w (T_j)$ by #xr("weighted-rules"). There are at most $exp(n H(p))$ words of this composition, where $p_j=n_j slash n$. Indeed the total probability of those words under the independent law $p$ is at most one. Summing over the polynomially many compositions adds only $O(log(n+1))$. Divide by $n$ and pass to the limit.

  For the copying assertion count the new letters in one zero class, remembering the original types on the old legs. Apply #xr("copy-label") to the readable word of size at most $m^n$ on each such type. Now start with $n$ copies of the readable sum and keep the words of one composition at an old reader. Copy this word to all legs, paying at most $(G-g(A))log M$ with $M=n! slash product_j (n_j!)$. Every leg can now sort the factors alike, retaining the sorting information as the word. The score is unchanged. The result is a common label of size $M$ times $product_j T_j^(n_j)$ with additive scores. By the exact product rule,
  $ n Phi_w (sum_j T_j)>= g(A)log M + sum_j n_j Phi_w (T_j). $
  Approximate any law by compositions and use $n^(-1)log M -> H(p)$. This also covers the case of coincident positions, by grouping and ungrouping.
]

#cor([Varying a placement],key:"weighted-motion")[
  For fixed nonzero $T$ the value $Phi_w (T;x)$ is jointly convex in the planar positions $x$ and the scores $w$. If the plane is homogeneous it is positively homogeneous in the same variables. The transport bound of #xr("wire-move") holds with the scores fixed.
]

#proof[
  At fixed type the expression is convex by #xr("coupled-move") and linearity in scores. Take the supremum. Scaling follows from the same formula. Each alphabet of size $m$ contributes at most $n log m$ times its displacement to the transport of the type in the $n$th power.
]

== A formula using minors <sec-type-minors>

We can now evaluate all matrices on two legs. This calculation will guide our interpretation of the heights attached to the rows and columns of a linear map.

#prop([Successive weights],key:"weighted-minors")[
  At two sites a distance $L$ apart, let a rational matrix $T$ of rank $r>0$ have row scores $a_i$ and column scores $b_j$. Let $s_k$ be the largest sum of the selected row and column scores among nonzero minors of order $k$, and $s_0=0$. Then $d_k=s_k-s_(k-1)$ is decreasing in the weak sense and
  $ Phi_w (T) = LS_L ((d_1,...,d_r)). $
]

#proof[
  Pick a nonzero entry of largest total score. Its row score dominates every other row score in its column among nonzero entries. Thus we may clear its column by adding multiples of its row to those other rows, using only maps which send a letter to letters of equal or smaller score. The inverse operations have the same property. Clear its row in the same way. Each operation preserves $Phi_w$ by #xr("weighted-rules"). It also preserves every $s_k$. In the expansion of a minor, a changed row can only have come from a row of at least its score, and the same is true of columns. Use the inverse for the other direction.

  Continue in the complementary rectangle. At the end only a matching of $r$ entries remains. Its $k$ highest scores have sum $s_k$, giving the assertion about differences. Each of these entries is a scalar of unweighted value zero. The matching is their direct sum, so #xr("weighted-entropy") finishes the calculation.
]

#ex([The cost of losing a pivot])[
  With row scores $(3,0)$ and column scores $(2,0)$, compare
  $ mat(1,1;1,0) quad "and" quad mat(0,1;1,0). $
  Both have determinant $-1$. The successive weights are $(5,0)$ and $(3,2)$. For a positive distance $L$ the first value exceeds the second. As $L -> infinity$ the leading terms $L log 2+5 slash 2$ agree. The first distinction occurs in the variance of the two weights, at order $1 slash L$.
]

== Which probability laws support a score? <sec-type-marginal>

Fix a placement in the plane. Let $P_T$ consist of lists of marginals $p=(p_v)$ of joint probability laws supported on $supp T$. The type construction has a dual interpretation on this polytope. Take the closure of all pairs
$ (tau slash n, Phi(T_[tau]) slash n) $
for nonzero fine types. For each $p$ let $R_T (p)$ be the highest point over $p$, meaning its last coordinate.

#thm([The value at given marginals],key:"marginal-value")[
  The function $R_T$ is defined everywhere on $P_T$, upper semicontinuous and concave. It satisfies, for every site $o$,
  $ 0<=R_T (p)<=sum_v d(o,x_v) H(p_v), quad
    Phi_w (T)=max_(p in P_T)(R_T (p)+ p dot w). $
  The maximizing laws of marginals form exactly the subdifferential of $w mapsto Phi_w (T)$.
]

#proof[
  Every nonzero type gives the marginals of an empirical law on the support. Conversely any rational joint law there gives a nonzero type by listing its outcomes in the prescribed proportions. The projection of the closure therefore fills the polytope, by compactness. Indeed all values are bounded between zero and $Phi(T)$. At leg $v$ there are at most $exp(n H(p_v))$ retained words of marginal $p_v$. Apply #xr("wire-box") and continuity of entropy.

  Given two types, concatenating the words gives a projection of the larger combined type onto their product, whose value is the sum of the two values. Repeating the types different numbers of times thus gives the concavity inequality at rational proportions. Compactness gives the same inequality for limits and also upper semicontinuity. Maximizing the affine expression over the closure gives the stated formula by definition.

  Every maximizer supplies a supporting vector. In direction $h$, the right derivative is the largest $p dot h$ among maximizers. For the upper bound, pass to a convergent subsequence of maximizers at $w+t h$ as $t$ decreases to zero. Upper semicontinuity gives a maximizer at $w$. The lower bound uses any such maximizer directly. Since the set of maximizers is compact and convex, separation excludes every other vector from the subdifferential.
]

For a matching on two legs the common law of the matched indices is $p$ and $R_T (p)=L H(p)$. Indeed a retained type is a matching of size the multinomial coefficient for its counts. Thus ordinary Shannon entropy is recovered on the diagonal. For an arbitrary tensor the same operation measures what remains of a type after the local linear operations have been taken into account.

#source[Project 11, #raw("P/M27089.lean"), structures and definitions #raw("w315049"), #raw("v804236") and #raw("w167355"). The first-coefficient assumption in the structure follows here by distributing degrees over the legs. For a reconstruction of this part of the archive see Jeremy Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=95")[_An arithmetic system of measured subspaces_], §5.3. The argument with minors gives an intrinsic calculation of the weighted value in the two-leg case.]

#problems[
#exercise([Long wires])[
  Prove that for $L -> infinity$ the expression in #xr("weighted-minors") equals $L log r$ plus the mean of the $d_k$ plus their variance divided by $2L$, up to $O(L^(-2))$. Find the next coefficient.
]
#exercise([The derivative of a type])[
  At a differentiability point in the scores, show that the normalized count vectors of all asymptotically maximizing types converge to the gradient. Interpret this vector as a list of marginal probability laws.
]
]
