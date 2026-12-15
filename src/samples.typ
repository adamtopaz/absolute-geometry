#import "style.typ": *

= The cost of conditioning <ch-samples>

#intro[To measure a subspace attached to a random variable we shall encode a large number of copies at once. It helps to prescribe exactly how often each outcome occurs. But separate prescriptions on two samples differ from a prescription on their product. Here we bound the effect of passing from one to the other by the logarithm of a density times a small geometric factor. This will let us work with arbitrary positive probabilities, even when integer frequencies can only approximate them.]

== A finite inequality <sec-condition-cost>

Take a nonzero tensor $T$ with scores $w$ and a letter $u$ in a finite set $U$ readable at a nonempty set of legs $A$. Suppose a finite group acts transitively on $U$ by symmetries of the array. This means that each group element acts by permutations of the alphabets preserving scores and entries, and carrying the reading to its translate. Write $T_D$ for the part of $T$ on which $u in D$. For a spectral value write $G=g(V)$ for the weight of all legs and $a=g(A)$.

#thm([Restriction to a fraction of the letters],key:"density-law")[
  For every nonempty subset $D subset.eq U$ of density $alpha=abs(D) slash abs(U)$,
  $ G log alpha <= Phi_w (T_D)-Phi_w (T)<= a log alpha. $
  Equivalently, on subtracting $a$ times the logarithm of the number of allowed letters, the loss lies between zero and $(G-a)log(1 slash alpha)$.
]

#proof[
  *The upper bound.* Use all $m$ elements of the group. Each letter belongs to exactly $k=m alpha$ translates of $D$, counting repetitions. Start with $T Delta_A (k)$. Each reader can replace the extra letter by the corresponding group element in a fixed enumeration of the translates containing $u$. All readers agree. The result is a sum of $m$ parts with their index readable on $A$. Each part has the value of $T_D$, by symmetry and removal of constant indices. The uniform law in #xr("weighted-entropy") gives
  $ Phi_w (T)+a log k >= Phi_w (T_D)+a log m. $

  *The lower bound.* In $U^n$, any nonempty remainder has at least the fraction $alpha^n$ of its elements in some translate of $D^n$, by averaging over the product group. Greedily remove these intersections. The number left after $l$ steps is at most $abs(U)^n exp(-l alpha^n)$. Thus at most
  $ ceil((1+n log abs(U))alpha^(-n)) $
  steps are needed, with the singleton case immediate. Projecting onto one removed part at one reader gives a restriction of a translate of $T_D^n$. These parts sum to $T^n$. Apply #xr("weighted-entropy"), bound the sum by its largest term with the logarithmic error, and divide by $n$. The power law gives the other inequality as $n -> infinity$.
]

#ex([Both constants are sharp])[
  Take $T=Delta_A (m)$ with zero scores. The upper bound is an equality. For $T=Delta_V (m)$, using the same designated readers $A$, the lower bound is an equality. Both arrays have the same list of possible readings at $A$.
]

The transitivity hypothesis is essential. If letters have different scores, projecting away the large ones can cost arbitrarily much. We will use the lemma for strings of outcomes of *fixed counts*. The symmetries permute the places in a string, even when individual outcomes have very different probabilities.

== Lists of prescribed counts <sec-balanced-lists>

Let $A$ now denote a finite experiment. We permit strictly positive real probabilities for this construction. Put $n=2^j$ and
$ b_j = sqrt(2 slash n). $
Choose integers $m_a=n p_a+O(1)$ with sum $n$. For example round down and distribute the missing units. For uniform binary blocks use exact counts once $j$ is large enough. Write $Omega=Omega_(A,j)$ for the lists of length $n$ with counts $m_a$. For a partition $Y$ write $[u]_Y$ for the list of its classes and put
$ h_j (Y)=log card\{[u]_Y:u in Omega\}. $
Permutations of the places act transitively. For any chain of partitions ending with the full partition, the maps between the successive class-list sets are surjective with equal fiber sizes.

#lem([The entropy of a list],key:"list-entropy")[
  Write $m_C=sum_(a in C) m_a$ for a class of $Y$. Then
  $ h_j (Y)=log frac(n!,product_(C in Y) m_C !)=n H(Y)+O(log(n+1)). $
  On a strictly increasing chain $0=Y_0 prec Y_1 prec dots prec Y_s=1$ we can identify $Omega$ with a product of sets of sizes $q_1,...,q_s$ such that reading $Y_i$ means reading the first $i$ coordinates. In these coordinates
  $ log q_i=h_j (Y_i)-h_j (Y_(i-1)). $
]

#proof[
  All arrangements of the class counts occur, by permutation. Use $log(k!)=k log k-k+O(log(k+1))$. Replacing the empirical probabilities by the original ones changes the main term by $O(1)$, since the latter are positive on a fixed finite set. Number the elements of each successive fiber by a bijection with a fixed set for that step. The numbers along the path to the full list are the asserted coordinates.
]

#defn([Correction at a flag],key:"flag-correction")[
  For a positive observation flag $x$ of #xr("flag-energy") set
  $ c_j (x)=frac(b_j,2) integral_0^infinity h_j (x(t)) dif t
          =frac(b_j,2) sum_i xi_i log q_i . $
  In the last expression use a chain containing the flag. The coordinate $xi_i$ is the last level retaining the $i$th letter, zero if unused.
]

The correction is usually of order $sqrt(n)$. An $O(log(n+1))$ error in any list entropy contributes just $o(1)$ to it. The factor one half will be explained by the horizontal sides of a trapezoid.

== Two readers and auxiliary readings <sec-change-lists>

Place the full list $u$ at two endpoints $P,Q$ at distance $L>0$. At each end allow a further index from a fixed finite set. Take a fixed nonzero matrix of coefficients between those indices, independent of $u$, and repeat it for every $u$. Auxiliary legs record class lists, possibly with the index of the corresponding end. At a given auxiliary leg the partition may depend on that index, in which case we include the index. Scores depend only on the two endpoint indices and may depend on $j$. Assume a bounded number of auxiliary legs, each at distance $O(b_j)$ from its end.

For such a tensor write its *normalized value* as
$ Phi_w (T)-L log abs(Omega). $
The reader set for the full list consists of the two endpoints. By #xr("wire-move"), $L<=G<= L+O(b_j)$. Permutations of list places are symmetries. Thus imposing a restriction of density $alpha$, with normalization changed to the retained size, changes the normalized value by at most
$ O(b_j) log (1 slash alpha). $

#prop([Rounding and change of sample],key:"round-lists")[
  Changing the bounded rounding errors changes normalized values by $o(1)$. Pulling back all partitions along any refinement of experiments has the same property. Both assertions include scores formed by adding or subtracting finitely many corrections #xr("flag-correction") for the partitions involved.
]

#proof[
  For two choices of counts $m,m'$ put $d_a=min(m_a,m'_a)$. On each side prescribe an initial string with the excess counts above $d$. Its length is bounded, and its probability under the uniform law on the lists is bounded away from zero for large $n$. This follows by sampling without replacement and strict positivity of each $p_a$. On deleting this string both sides have exactly the same list set. Deletion is reversible at each leg because any needed index is known there. Apply #xr("density-law") on each side. Changes to the corrections tend to zero by #xr("list-entropy").

  For a refinement $B -> A$, choose the counts on $B$ first and sum them on the fibers to give the counts on $A$. The list map has fibers of a common size $k$. Number them the same way at both ends. The tensor on $B$ is the product of the tensor on $A$ and $Delta_(\{P,Q\}) (k)$, since all auxiliary readings factor through the smaller list. The corrections agree and $L log k$ is exactly absorbed by the normalization. The first assertion allows all other choices.
]
== Products and conditioning over a base <sec-list-products>

#thm([Independent lists],key:"independent-lists")[
  For the independent product of $B,C$, suppose each auxiliary reading is a pair consisting of one reading on each factor, either of which may be constant. One can use $Omega_B times Omega_C$ in place of $Omega_(B tensor C)$ with an error $O(b_j log(n+1))$ in normalized value. The same error allows replacing each correction for a paired flag by the sum of its two corrections.
]

#proof[
  Choose the joint counts first and use the marginal counts. In the full Cartesian product of the two marginal list sets impose the given joint counts. The logarithm of their density is
  $ n (H(B,C)-H(B)-H(C))+ O(log(n+1))=O(log(n+1)). $
  Here and below $H(B)$ denotes the entropy of the full observation of $B$. The two lists can be permuted separately in the unrestricted array, since the auxiliary readings are pairs. Apply #xr("density-law") there. The entropy statement also applies to each pair of readings. Integrating over finitely many fixed intervals proves the assertion on corrections. The rounding proof costs $O(b_j)$ on the normalized tensor and at most $O(b_j log(n+1))$ on corrections.
]

There is a useful conditional version. For a refinement $B -> A$, let $B_a$ be the fiber with the conditional law. A list on $B$ decomposes bijectively as a list on $A$ and a list on each $B_a$ of length $m_a$. Read the occurrences of $a$ in their order in the base list. The inverse operation interleaves these lists. All counts are induced from the top sample.

#prop([Splitting over a base],key:"fiber-lists")[
  Suppose each auxiliary reading $Y$ is either constant or determines the base $A$. In the latter case it is equivalent, leg by leg, to the base list and the family of fiber readings $Y_a$. One has exactly
  $ h_j (Y)= log abs(Omega_A)+sum_(a in A) log card\{[v]_(Y_a): v in Omega_(B_a)\}, $
  where the fiber list sets use the indicated lengths and counts.

  For two refinements $B,C$ of $A$ take their conditionally independent coupling of #xr("atomic-topology"). If the nonconstant readings determine $A$ and on each fiber are pairs of readings from the two sides, one may use the list set
  $ Omega_A times product_(a in A) (Omega_(B_a) times Omega_(C_a)) $
  in place of the joint list set, with normalized error $O(b_j log(n+1))$ including the corresponding corrections.
]

#proof[
  A reading determining $A$ knows exactly how to undo the interleaving. This proves the bijections and the first formula. In the second assertion we can permute the base list and every constituent list separately, in the split description, since each active letter is already a tuple of these readings. The restrictions on joint counts are now independent from fiber to fiber. Their logarithmic densities are $O(log(n+1))$ in each fiber by the calculation of #xr("independent-lists"), since $m_a=n p_a+O(1)$ and the induced counts differ by bounded errors from the prescribed conditional frequencies. The number of fibers is fixed. Apply #xr("density-law") to the combined restriction. For corrections use the first formula and the same calculation for each active reading.
]

#ex([Where the factors in the chain rule come from])[
  For the full reading, divide the first formula of #xr("fiber-lists") by $n$ and pass to the limit. A fiber contributes its entropy times $lim m_a slash n=p_a$. Thus the coefficient $p_a$ has a concrete origin as the proportion of places available to the corresponding list. For squared lengths this will give a scale factor $sqrt(p_a)$ on the fiber.
]

#source[Project 11, #raw("P/M70545.lean"), definitions #raw("w731238"), #raw("w856124"), #raw("v489123") and #raw("w514920"), gives the lists, logarithmic counts, length scale and correction for fair bits. See #raw("P/M89896.w777141") for the product entropy comparison and Rodgers, #link("https://www.everythingequation.com/publications/research-editions/measured-subspaces.pdf#page=96")[_An arithmetic system of measured subspaces_], Construction 5.9, for simultaneous sampling. The finite density inequality here uses an exact counting argument in one direction and a greedy covering in the other. It gives rounding and conditional versions on the experiment site.]

#problems[
#exercise([A common coin])[
  For two lists of balanced bits of length divisible by four, find the exact density of pairs with all four joint counts equal. Give an asymptotic equivalent using Stirling's formula, including its constant.
]
#exercise([Sharing a constrained word])[
  Suppose every leg reads $u$. Show that the upper and lower bounds in #xr("density-law") coincide for every $D$. Deduce the same conclusion under the weaker condition that the convex hull of the readers contains all legs in a spectral plane.
]
]
