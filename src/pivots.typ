#import "style.typ": *
#let Hb=math.op("H₂")
#let sc=math.op("sc")

= Ordered elimination and entropy <ch-pivots>

#intro[Consider a system of integral columns, one for each coordinate. We remove one coordinate at a time, subtracting a multiple of it from any later coordinate. We will bound the total of all the indices encountered in doing so. The coefficient of a subtraction enters through its absolute value and the relative weights assigned to the two coordinates.]

== The contribution of a pivot <sec-pivot>

Give the coordinates of a finite subspace $S subset.eq W^n$ real weights $a_i$. Choose an order, written as $1,dots,n$ after reindexing, and choose any integers $v_(k i)$ for $k>i$. Starting with $S_0=S$, form
$ H_i ((z_k)_(k>=i))=(z_k-v_(k i) z_i)_(k>i), quad S_i=H_i S_(i-1). $
Write $l_i=r(S_(i-1))-r(S_i)$. These numbers are between zero and one since the kernel of $H_i$ is one whole coordinate up to a change of basis. Their sum is $r(S)$.

#defn([Elimination score],key:"pivot-score")[
  The row cost and the score of this choice of ordered pivots are
  $ L_k=log (1+sum_(i<k) abs(v_(k i)) exp(a_k-a_i)), $
  $ sc(S,a;v)=sum_(i=1)^n (I(H_i,S_(i-1))+a_i l_i-L_i). $
  The symbol $v$ includes the order. The empty elimination has score zero.
]

Adding $c$ to all weights increases the score by $c r(S)$. In a row where every nonzero $v_(k i)$ satisfies $log abs(v_(k i))<=a_i-a_k$ we have
$ L_k<=log(1+card braces(i<k:v_(k i)!=0)). $
Keeping the exponential weights permits all integer subtractions without a separate size restriction.

A *box* is a direct sum $D=⨁_k U_k$ of generating cuts, including the zero and whole subspaces. Put
$ Hb(t)=-t log t-(1-t)log(1-t), quad
  H(D)=sum_k Hb(r(U_k)), $
with $0 log 0=0$, and define
$ H(D,a)=H(D)+sum_k a_k r(U_k). $

#thm([Entropy bound for every elimination],key:"pivot-entropy")[
  For a box $D$ and arbitrary real weights and integer pivots,
  $ sc(D,a;v)<=H(D,a)-sum_k r(U_k)L_k. $
]

#proof[
  *The ordered columns.* Put $w_i=e_i+sum_(k>i) v_(k i) e_k$ and $T_i=D+sum_(j<=i) w_j W$. The columns form a unit triangular matrix, so $T_n=W^n$. Quotienting by the first $i$ column directions amounts to applying $H_i dots H_1$. Indeed each earlier $H_j$ simply deletes a zero coordinate of $w_i$ until it is time to eliminate $w_i$ itself. In the basis $w_1,dots,w_i,e_(i+1),dots,e_n$ the subspace $T_i$ is
  $ W^i ⊕ S_i. $
  Here $S_i$ is computed starting with $S_0=D$. The successive column demands in #xr("ordered-index") are therefore $1-l_i$.

  At a prime the local index for adjoining $w_i$ is $I_p (H_i,S_(i-1))$. To see this, use the same integral basis change. After the earlier $i-1$ coordinates, the new column releases one full coordinate. The other coordinates of the old pure subspace project to $H_i P_p (S_(i-1))$. More explicitly the change $(z_i,z') |-> (z_i,z'-v z_i)$ sends the new direction to the first axis and is unimodular. Adding that axis integrally makes the sum the direct sum of the entire axis and the projected image. The saturation replaces just this latter image by $P_p (S_i)$. This gives the claimed index.

  *The row laws.* Apply #xr("ordered-index") to $D$ and the columns $w_i$. The initial standard column in row $k$ has weight $r_k=r(U_k)$, since it is supported only in that row. Write $b_(k i)$ for the mass assigned by row $k$ to the new column $i$, and $w_(k i)$ for its entry. Then
  $ sum_i b_(k i)=1-r_k, quad sum_k b_(k i)=1-l_i. $
  The contribution of row $k$ to the entropy bound is at most
  $ Hb(r_k)+(1-r_k)L_k+sum_i b_(k i)(a_i-a_k). $
  Indeed condition on choosing one of the new columns and apply the logarithmic sum inequality to the numbers
  $ abs(w_(k i)) exp(a_k-a_i), $
  whose sum is $exp(L_k)$. Explicitly, for probabilities $p_i$ supported on positive $c_i$ one has $sum_i p_i log(c_i slash p_i)<=log sum_i c_i$ by concavity of the logarithm. The conditional part is zero if $r_k=1$.

  Summing the terms involving the weights gives
  $ sum_(k,i) b_(k i)(a_i-a_k)=sum_i a_i (r_i-l_i). $
  The ordered bound now reads
  $ sum_i I(H_i,S_(i-1))<=
     H(D)+sum_i ((1-r_i)L_i+a_i (r_i-l_i)). $
  Rearrangement proves the theorem.
]

#ex([One integer])[
  Start with $D=W ⊕ 0$ and at the first step send $(x,y)$ to $y-q x$ with $q!=0$. The first index is $log abs(q)$, the two rank drops are $0,1$ and the only nonzero row cost is $log(1+abs(q) exp(a_2-a_1))$. The score is
  $ a_1+log frac(abs(q) exp(a_2-a_1),1+abs(q) exp(a_2-a_1))<=a_1. $
  The right side of #xr("pivot-entropy") is $a_1$. It can be approached arbitrarily closely with finite weights.
]

== An auxiliary extremum <sec-auxiliary-score>

We can eliminate a subspace together with any number of extra cuts, provided we subtract the full bound for these cuts. This gives a functional that measures the largest possible gain.

#defn([An extremal function],key:"auxiliary-gain")[
  On a finite subspace $S$ put
  $ Phi_0 (S)=sup_(D,a,v)
    (sc(S ⊕ D,(0,a);v)-H(D,a)), $
  where $D$ runs over all boxes with arbitrary weights $a$ and the elimination may mix the two groups of coordinates. The weights on $S$ are zero. The box may be empty. We allow infinity until finiteness is proved.
]

The same supremum with all weights on $S$ set to $t$ is $Phi_0 (S)+t r(S)$. Indeed translate *all* coordinates by $t$ and use $r(S ⊕ D)=r(S)+r(D)$. The weights of the extra coordinates still range freely.

#prop([Elementary operations],key:"auxiliary-ops")[
  The function $Phi_0$ is invariant under coordinate permutations and block permutations of the sample. It satisfies
  $ 0<=Phi_0 (S), quad Phi_0 (D)<=H(D), $
  $ Phi_0 (S)+Phi_0 (T)<=Phi_0 (S ⊕ T), $
  $ Phi_0 (S ⊕ D)<=Phi_0 (S)+H(D). $
]

#proof[
  The symmetries carry every elimination and every auxiliary box to another with the same score and cost. With no auxiliary coordinates and all $v_(k i)=0$ the score is nonnegative. Apply #xr("pivot-entropy") to two boxes together to prove the box bound. For superadditivity use the two eliminations in parallel, meaning concatenate the orders with no coefficients between the two lists. The indices add since the map on the other coordinates is the identity. For the last inequality move $D$ to the auxiliary list with weights zero. This increases the subtracted amount by $H(D)$.
]

The direction of superadditivity is important. It permits extra gain from mixing coordinates. We will use repetition and a separation argument to obtain a genuinely additive function. First we must control the effect of two linear operations.

#source[The elimination with an admissibility condition on the entries is #raw("M56815.w332342") of project 11. The box quantity is #raw("w509441") there and its bound is #raw("w332342.w044907"). The family of attainable lower bounds for the auxiliary extremum is described by #raw("M66127.w624801"). The exponential row costs above follow by retaining the entry sizes in the row entropy calculation.]

#problems[
#exercise([An extra zero coordinate])[
  Prove $Phi_0 (S ⊕ 0)=Phi_0 (S)$ for a zero subspace in any number of coordinates. Prove the same assertion with any number of full coordinates.
]

#exercise([Varying the weights])[
  Fix the subspace, the order and the integer coefficients. Prove that the score is concave in the weights and compute its gradient. Interpret the stationary equations for the score after subtracting $H(D,a)$ on a box.
]

#exercise([Entropy slack])[
  Express the difference between the sum of the row bounds in the proof of #xr("pivot-entropy") and the value of the chosen row law as a sum of relative entropies. Identify the rows on which equality must hold if the final bound is exact.
]
]
