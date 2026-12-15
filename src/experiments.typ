#import "style.typ": *

= Descent for experiments <ch-experiments>

#intro[Shannon entropy assigns a number to a single distribution. An observation, however, can be read together with other observations on the same sample. The geometry we need remembers which readings share information. We give two equivalent descriptions, by descent on finite experiments and by finite changes of coordinates on a universal sample space.]

== The category of refinements <sec-exp-site>

Recall the definitions of state, deterministic arrow and random variable in #xr("sec-markov"). Let $ER$ be a skeleton of the category of finite nonempty sets with strictly positive rational probability masses. A morphism $f:B arrow.r A$ is a function with
$ p_A (a)=sum_(b:f(b)=a) p_B (b). $
All such functions are surjective. We call $B$ a refinement of $A$ along $f$. We write $*$ for the one-point state, $U_n$ for the uniform state of size $n$, and $A tensor B$ for the independent product with masses $p_A (a)p_B (b)$.

#prop([Atomic topology],key:"atomic-topology")[
  Give $ER$ the topology in which every nonempty sieve covers. This is a subcanonical Grothendieck topology. Every object admits a cover by a uniform state.
]

#proof[
  Given $B arrow.r^f A arrow.l^g C$, the set of compatible pairs carries the strictly positive rational law
  $ p(b,c)= frac(p_B (b) p_C (c),p_A (a)), quad a=f(b)=g(c). $
  Summing over either coordinate gives the other marginal. This supplies a common refinement of any two arrows to $A$, hence pullback of a nonempty sieve is nonempty. The other two topology axioms are immediate.

  To descend a function on $B$ along $f$, apply compatibility to the two projections of this law with $C=B$ and $g=f$. The function has equal values at any two members of the same fiber and hence factors uniquely through $A$. Its output law is unchanged. This proves the sheaf property both for functions into a fixed set and for functions with a prescribed output law. In particular every representable $h_C$ is a sheaf. Finally clear denominators of the masses of $A$, assigning the corresponding number of equally likely outcomes to each of its points.
]

The common refinement in the proof is a choice of coupling. A categorical pullback would have to receive a map from every other coupling. For example, two fair bits over the one-point state can be identical or independent. No object of $ER$ with projections to the two bits could accommodate both, since the joint law of its projections would be fixed.

#prop([Unlabeled information],key:"partition-sheaf")[
  Partitions of the sample form a sheaf $Π$ on $ER$, with pullback of equivalence relations. It has the description
  $ Π iso ⨿_(A "up to isomorphism") h_A slash Aut(A). $
]

#proof[
  Let a partition of $B$ have equal pullbacks under the two projections of the self-coupling over $A$. If $b,b'$ lie in a common fiber, compare the points $(b,b)$ and $(b,b')$. Their first coordinates agree, so their second coordinates lie in the same block. The partition is therefore the pullback of a unique partition of $A$. Labeling the blocks by their quotient state gives the description, since two choices of labels for the same state differ by a measure-preserving permutation.
]

Write $X ≼ Y$ when $X$ is a function of $Y$. Equivalently the kernel relation of $Y$ refines that of $X$. The least upper bound is the joint observation $X ∨ Y$, represented by $(X,Y)$. We often write $H(X,Y)$ for its entropy. The greatest lower bound is the finest observation determined by each separately. It can have strictly less entropy than the mutual information of the two variables.

== Couplings and channels <sec-couplings>

Let $pi$ be a rational coupling of $B,C$, allowing zero entries. Its positive support is an object $A_pi$ of $ER$. We have a natural product decomposition in sheaves
$ h_B times h_C iso ⨿_pi h_(A_pi). $
Indeed a simultaneous sample map to $B$ and $C$ factors uniquely through the support of its joint law. That law is unchanged on refinement. For a product over $h_A$ one takes only couplings supported on compatible pairs.

#thm([The entropy characterization],key:"maximum-ent")[
  Among the components over $h_A$ there is a unique component of largest entropy. Its law is the conditionally independent law used in #xr("atomic-topology"), of entropy $H(B)+H(C)-H(A)$.
]

#proof[
  Denote that law by $p$ and a competing one by $q$. Using the prescribed marginals,
  $ H(B)+H(C)-H(A)-H(q)
       =sum_(q(b,c)>0) q(b,c) log frac(q(b,c),p(b,c)). $
  By $-log t>=1-t$, the sum is at least $1-sum_(q>0) p>=0$. Equality requires $p=q$ on the support of $q$, hence everywhere.
]

The entropy here is precisely the normalized real reading of #xr("padding"). The theorem gives the usual inequality $H(X ∣ Y,Z)<=H(X ∣ Y)$, where $H(X ∣ Y)=H(X,Y)-H(Y)$. Apply it over $Y$ to the two laws of $(X,Y)$ and $(Y,Z)$. Equality is conditional independence. We shall repeatedly use the chain rule in the form
$ H(X,Y ∣ Z)=H(X ∣ Z)+H(Y ∣ X,Z). $

#cor([Recovering stochastic composition],key:"stoch-comp")[
  A state-preserving stochastic matrix from $B$ to $A$ amounts to choosing a component of $h_B times h_A$. To compose two such correspondences, take the component of maximal entropy over the middle state and project to the two outside states.
]

#proof[
  Multiply row $b$ by its positive mass to turn a kernel into a coupling. For couplings $pi_(B A)$ and $pi_(A C)$ the prescription gives
  $ pi_(B C) (b,c)=sum_a frac(pi_(B A) (b,a) pi_(A C) (a,c),p_A (a)). $
  Dividing by $p_B (b)$ gives matrix multiplication, proving associativity. The diagonal coupling is the identity.
]

#ex([Strictly more information than a common factor])[
  Two fair bits agree with probability $3 slash 4$ and disagree with probability $1 slash 4$, with the joint law invariant under exchanging zero and one. Every pair has positive mass. Their common factor is trivial because every value of one occurs with every value of the other. Their mutual information $H(X)+H(Y)-H(X,Y)$ is positive by strictness in #xr("maximum-ent").
]

== Points of an absolute space in an experiment <sec-random-points>

Let $T$ vary over the affine site of #xr("ch-charts") and $A$ over $ER$. Give the product category the topology generated by covers in the two variables separately. An absolute sheaf $X$ gives two sheaves
$ (T,A) |-> X(T), quad Obs(X)(T,A)=X(T)^A. $
The first is constant along experiments. The second parametrizes a random point of $X$ on a prescribed finite state. They are sheaves by the separate sheaf properties. Both operations preserve limits. The first is fully faithful since each state maps to $*$. For the second, full faithfulness holds with the following extra structure.

#defn([Change of the sample law],key:"change-law")[
  For each function $f:B arrow.r A$ of underlying sample sets, including those changing the law, $Obs(X)(T,A)$ has a pullback into $Obs(X)(T,B)$. A morphism of such systems is a morphism of the sheaves compatible with these additional maps.
]

With these maps, the individual inclusions $* arrow.r A$ determine the value of every component. Hence every morphism is the pointwise action of a single map $X arrow.r Y$. Without the extra compatibility a transformation can depend on the entire law. For example the expectation of a rational-valued variable defines a constant random variable, naturally for probability-preserving maps. This operation is the identity on constant variables but changes nonconstant ones.

#prop([Finite laws],key:"finite-laws")[
  For a fixed test $T$ the possible laws of random points on all rational states, identifying a sample with its refinements, form the set
  $ colim_(n "by divisibility") X(T)^n slash frak(S)_n. $
  The transition from $n$ to $m n$ repeats each entry $m$ times. These laws are finitely supported rational probability measures on the set $X(T)$. They are functorial in the test.
]

#proof[
  Refine each sample to a uniform state. Two uniform samples have the same law precisely when after a common replication they differ by a permutation. This follows by matching the entries with each fixed value. Every such law is realized by clearing denominators.
]

Sheafifying in $T$ gives a sheaf of finite laws. Its product of independent laws is obtained by taking all ordered pairs of entries. A test change pushes the weights forward and may merge equal values. This is why a partition attached to a random point is naturally studied on a fixed test before applying estimates involving its entropy.

#source[For the viewpoint of random variables as sheaves see #link("https://arxiv.org/abs/2503.02477")[Stein] and #link("https://alexksimpson.github.io/Papers/conditional-independence.pdf")[Simpson]. We use finite states with strictly positive rational masses so that uniform refinements are available.]
== A single universal sample <sec-universal-stream>

Let $N$ be a countable index set with finite alphabets $A_i$ of cardinalities at least two. Suppose every integer $m>=2$ occurs as a cardinality infinitely often. Equip
$ Omega=product_(i in N) A_i $
with independent uniform coordinates. We use only functions depending on finitely many coordinates. Denote by $U_I$ the uniform coordinate space of a finite subset $I subset.eq N$ and by $u_I:Omega arrow.r U_I$ the projection.

Let $G$ consist of the permutations that arbitrarily permute the words in some finite block $I$ and leave the other coordinates unchanged. Enlarging $I$ embeds its permutation group into that of any larger block. Write $cal(X)_A$ for the set of finite-coordinate maps $u:Omega arrow.r A$ of law $A$. We let $g$ act by precomposition with $g^(-1)$. Use the group topology with open subgroups $G_(u_I)$ fixing these projections. The stabilizer $G_u$ of any $u$ is open. A discrete $G$-set is continuous exactly when every element is fixed by one of the $G_(u_I)$.

#lem([Matching and lifting],key:"matching")[
  Each $cal(X)_A$ is a single nonempty orbit. If $B arrow.r A$ is a refinement then $cal(X)_B arrow.r cal(X)_A$ is onto. If $u,v in cal(X)_B$ agree over $w in cal(X)_A$, they are related by an element of $G_w$.
]

#proof[
  Clear denominators to obtain a map from a uniform alphabet onto $A$. For two maps of the same law, enlarge their blocks to a common block. Each letter of $A$ has fibers of the same cardinality for the two maps. Choose bijections of these fibers to produce a block permutation. If their compositions to $A$ agree the same permutation fixes that map. To lift a given sample of $A$ to $B$, use a fresh independent block with sufficient cardinality to sample the conditional law on every fiber of $B arrow.r A$.
]

#thm([Descent by finite permutations],key:"exp-equivalence")[
  Sheaves on $ER$ are equivalent to continuous discrete $G$-sets. Under this equivalence $h_A$ corresponds to $cal(X)_A$ and products of orbits split into their joint laws.
]

#proof[
  For a sheaf $F$ form $F_Omega=colim_I F(U_I)$ under restriction along projections. All restrictions along refinements are injective because such arrows cover. Finite permutations act on this union by pulling back along their inverses after enlarging the block as needed. Each element is fixed by the stabilizer of a projection through which it is represented. The union for $h_A$ is exactly $cal(X)_A$.

  Conversely a continuous discrete $G$-set $Z$ gives the presheaf
  $ A |-> Hom_G (cal(X)_A,Z). $
  This is a sheaf. For a cover $B arrow.r A$, a compatible map $cal(X)_B arrow.r Z$ has the same value on two lifts of an element of $cal(X)_A$. Indeed those lifts have a joint support in $ER$ over $A$ and agree after applying the compatibility there. The factorization through $cal(X)_A$ exists by surjectivity and is equivariant.

  To see that the constructions are inverse, maps $cal(X)_A arrow.r Z$ correspond to the $G_u$-invariants of $Z$ upon choosing $u in cal(X)_A$. For $u=u_I$ their union is $Z$ by continuity. In the other direction a section in $F(A)$ pulls back along $u$ to an invariant in $F_Omega$. This injection is onto. Given an invariant, enlarge $I$ so $u$ factors through $f:U_I arrow.r A$ and the invariant is represented by $z in F(U_I)$. For two arrows $s,t:B arrow.r U_I$ with $f s=f t$, choose $v in cal(X)_B$ lifting $u$ along their common composite. Both $s v$ and $t v$ are related to $u_I$ by elements of $G_u$ by #xr("matching"). Thus $s^* z$ and $t^* z$ have the same image under pullback by $v$, so they agree. By descent $z$ comes from $F(A)$. All identifications come from pullback and are natural.
]

For the alphabet consisting solely of fair bits the same argument applies to the full category of positive *dyadic* states, with one adjustment. Conditional masses need not be dyadic. To lift $u$ along $B arrow.r A$ enlarge its block until its cardinality clears the dyadic masses in $B$, and divide each existing fiber into the required integral sizes. Likewise arbitrary arrows to a common dyadic state admit a common refinement by matching the two induced maps from enlarged uniform bit spaces. The formula for conditional independence may give rational masses outside this smaller category. For descent of functions and partitions one can test two given points in the same fiber by swapping lifts of those points in a uniform bit space.

#source[The two coordinate systems are #raw("w656522") and #raw("v642603") in project 11, #raw("M64137.lean"), lines 13–49. Its renamings fix the coordinates outside a finite set and descend on that set to permutations. The orbit calculation explains why the invariance there is precisely the invariance needed for numerical functions of finitely many simultaneous observations. The statement about all sheaves is included here to control descent of subspaces later.]

#problems[

#exercise([A conditioning obstruction])[
  Give two dyadic states over the same dyadic state whose conditionally independent coupling fails to be dyadic. Verify the existence of a different dyadic coupling explicitly.
]

#exercise([Atoms])[
  Using the orbit description, prove that every sheaf is a coproduct of atoms, meaning nonempty sheaves with no proper nonempty subsheaves. Describe the automorphism group of an orbit $G slash H$ in terms of the normalizer of $H$.
]

#exercise([Mixtures])[
  Give the finite-law construction its flattening map from a law of laws to a single law. Verify associativity by clearing denominators and compare with the substitution of choices in #xr("ch-choices").
]
]
