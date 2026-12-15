#import "style.typ": *
#let square-wires(mode,name) = {
  let vertices=((8pt,8pt),(74pt,8pt),(74pt,74pt),(8pt,74pt))
  let tags=((0pt,-3pt),(78pt,-3pt),(78pt,71pt),(0pt,71pt))
  let pairs=(((0,2),(1,3)),((0,1),(3,2)),((0,3),(1,2))).at(mode)
  let stroke-line=0.5pt+rule
  block(width:86pt,height:110pt)[
    #place(top+left,dx:8pt,dy:8pt,rect(width:66pt,height:66pt,stroke:stroke-line))
    #for (k,edge) in pairs.enumerate() {
      let a=vertices.at(edge.first())
      let b=vertices.at(edge.last())
      let col=if k==0 {green} else {warm}
      if mode==0 and k==1 {
        place(top+left,line(start:a,end:b,stroke:3.6pt+white))
      }
      place(top+left,line(start:a,end:b,stroke:1.28pt+col))
    }
    #for (k,pt) in vertices.enumerate() {
      place(top+left,dx:pt.first()-2.3pt,dy:pt.last()-2.3pt,circle(radius:2.3pt,fill:ink))
      let lab=tags.at(k)
      place(top+left,dx:lab.first(),dy:lab.last(),text(size:8pt)[#k])
    }
    #place(top+left,dx:0pt,dy:88pt,box(width:82pt,align(center)[#name]))
  ]
}

= Detecting a Euclidean plane <ch-plane>

#intro[We have proved strong restrictions on the possible metrics. A tree still satisfies them all. To force a plane we need one configuration of four points for which one pairing is strictly longer than both other pairings. In this chapter we isolate the exact existence question, in geometric and in arithmetic terms.]

== Three pairings <sec-three-pairings>

A *modular plane* is a modular spectral space with underlying metric the usual distance on $RR^2$. Call it homogeneous if $Phi(T;t x)=t Phi(T;x)$ for simultaneous dilations $t>=0$.

#prop([Four distances in pairs],key:"square-test")[
  A homogeneous modular plane exists if and only if a modular spectral space contains four points with
  $ d_(0 2)+d_(1 3)>max(d_(0 1)+d_(2 3), d_(0 3)+d_(1 2)). $
]

#proof[
  For necessity take a unit square in cyclic order. For sufficiency work in a modular geodesic extension of the four points. If a distance function on a unit-speed segment is positive and differentiable at an interior point with derivative of magnitude less than one, #xr("spectral-half") and #xr("local-plane") give the result.

  Otherwise, for a segment $gamma$ of length $l$ and a point $z$, the function $f(s)=d(gamma(s),z)$ satisfies
  $ f(s)=max(f(0)-s, f(l)-(l-s)). $
  The lower bound follows from the triangle inequality. At every differentiability point with $f(s)>0$, a supporting line of slope $-1$ or $1$ gives the reverse bound using the left or right endpoint. It holds also when $f(s)=0$, and convexity gives a dense set of differentiability points.

  Take the segment from point $0$ to point $2$. For $z=1$ choose $s$ where the two affine functions agree, possible by the triangle inequality. Bound $d_(1 3)$ by the sum of the distances from $1$ and $3$ to $gamma(s)$. For each of the two terms in the maximum for point $3$, take the opposite endpoint for point $1$. This gives
  $ d_(1 3)<=max(d_(1 2)+d_(0 3), d_(0 1)+d_(2 3))-l, $
  contrary to the hypothesis.
]

The hypotheses can be expressed entirely on the semiring of four-legged rational tensors. A value there is normalized by the price of a letter shared by all four. Multiplying all distances by a common positive factor has no effect on the strict inequality.

== Crossed equalities <sec-four-cycle>

Write $X_N,H_N,V_N$ for the products of two independent $2^N$-letter wires on the three pairings shown below. A crossing of drawn lines imposes no equality at the crossing. Each letter has its own two ends.

#align(center)[
  #grid(columns:(auto,auto,auto),gutter:32pt,
    square-wires(0,[$X_N$]),square-wires(1,[$H_N$]),square-wires(2,[$V_N$]))
]

A term on the four sides has the form
$ 2^(-h)L(H_p V_(N-p)), quad 0<=p<=N, quad h in NN, $
where $L$ is a sign restriction with output alphabet of size $2^N$ at each corner. Thus each corner has two incident labels and one output variable. The split $p$ is allowed to differ from term to term. The target $X_N$ has entries $bold(1)_(x_0=x_2) bold(1)_(x_1=x_3)$.

#defn([Four-cycle obstruction],key:"four-cycle")[
  There are $delta>0$ and an integer $C>=1$ such that for arbitrarily large $N$ no sum $A$ of at most $2^(delta N)$ such terms satisfies
  $ 2^(-C N) X_N approx_(2^(-2C N)) A. $
]

#thm([Geometric and arithmetic tests],key:"plane-equivalence")[
  The four-cycle obstruction is equivalent to the existence of a modular plane.
]

#proof[
  *If there is no plane.* By #xr("square-test") applied to the metric quotient of each modular point, for every $k>=1$,
  $ X_k ≼_M H_k ⊕ V_k. $
  Indeed the logarithmic value of $X_k$ is at most the larger of those of $H_k$ and $V_k$. Use #xr("tensor-dual").

  Fix proposed $delta,C$ and choose $k$ with $2 slash k<delta$. Write $N=k n+r$, $0<=r<k$. Apply #xr("mod-test") at power $n$ with multiplier $2^(-C N)$, copy rate $log 2$, and accuracy rate $4 C k log 2$. Expand the direct sum in the supply. There are $2^n$ words, each giving one product of side wires with total parameter $k n$. Tensor with $X_r$, which has $2^(2r)$ nonzero entries. Supply each entry as a pure tensor, padding the horizontal wires by $r$ bits fixed at zero. This preserves the sign convention. The total number of terms is at most $2^(2n+2r)$, eventually less than $2^(delta N)$, and the error is at most $2^(-2 C N)$. This contradicts the obstruction.

  *If there is a plane.* In the unit square choose $k=4$. For a shared label on the four corners $g<=3$ by a spanning tree. Thus
  $ Phi(X_k)=2 sqrt(2) k log 2
     > (2k+3)log 2 >=Phi(H_k ⊕ V_k). $
  To rule out failure of the obstruction, we show that such failure forces $X_k ≼_M H_k ⊕ V_k$.

  Fix rates $eta>0$ and $c>=1$ in #xr("mod-test"). Choose $delta k log 2<eta slash 4$ with $delta>0$ and choose $C$ with $C k log 2>2c+1$. By failure of the obstruction there are the indicated sums at every large $N=k n$. For any $theta$ reduce modulo one and multiply the comparison by the integer $floor(2^(C N) theta)$. The total error, including rounding $theta$, is at most $2 dot 2^(-C N)$ since the target entries lie in $0,1$.

  In each term write $p=k j+r$, $0<=r<k$. Take the word with $j$ horizontal and $n-j$ vertical factors in $(H_k ⊕ V_k)^n$. Its horizontal labels are short by $r$ bits and its vertical labels have $r$ bits to spare. Fix the excess bits at zero, and sum separately over the $2^(2r)$ choices of the missing bits on the two horizontal wires. This gives exactly the required side term as a sum of sign restrictions of the common supply, with its scalar outside. The constant overhead is at most $2^(2k)$ per term. The digit argument of #xr("sign-digits") now proves the comparison, contradicting the strict inequality.
]
== The existence input <sec-plane-existence>

The equivalence does not by itself provide an example. We now specify the external input used in the subsequent construction. There are two statements one can use.

#imp([Four-cycle obstruction in the arithmetic archive],key:"archive-cross")[
  #xr("four-cycle") holds.
]

#source[In project 11, #raw("M32970.lean"), the target is #raw("w747749"), one term is #raw("w737099.v080867") and the approximation is #raw("w746401"). The assertion #raw("w026558") is given by #raw("M91195.w423685"). The case $C=0$ allowed in the definition cannot witness the assertion, since the target would already be integral. The implication toward a plane goes through #raw("M84683.w481863") and #raw("M16933.w284285").]

#paper([Euclidean flats for modular comparison],key:"paper-flat")[
  In every positive integer dimension the Euclidean metric admits a modular spectral space over the rationals.
]

For the second input see OpenAI, #link("https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=16")[_Arithmetic tensor geometry_], Theorem 5.8. Its dyadic definition on integral representatives agrees with ours by #xr("two-precision"). We use only dimension two. Either input suffices, by #xr("plane-equivalence"). Both have substantial proofs outside this text. We will keep track of dependence on the common assertion that at least one modular plane exists.

== Selecting a plane <sec-flat-selection>

Write $K$ for the family of all homogeneous modular spectral planes, with the topology of pointwise convergence on every positioned rational tensor. Order it by pointwise comparison, denoted $Psi<=Phi$. The following selection works under the existence input. It will allow us to impose finitely many upper bounds while drawing a conclusion in the other direction.

#prop([Minimality and finite tests],key:"flat-choice")[
  The family $K$ is compact and nonempty. Its members are translation invariant. There exists $Phi in K$ minimal for the pointwise order. For every such $Phi$, every positioned tensor $U$ and $epsilon>0$, there are a finite list $cal(L)$ of tensors positioned in the closed unit disk and a $delta>0$ such that
  $ Psi in K, quad Psi(T)<=Phi(T)+delta quad (T in cal(L)) $
  imply $Psi(U)>=Phi(U)-epsilon$.
]

#proof[
  Apply #xr("local-plane") at the origin of a modular plane. This gives nonemptiness. For each fixed arrangement, the cost as a function of common translation is convex by #xr("coupled-move"). It is bounded above by #xr("wire-box") with the center translated at the same time. Thus it is constant on every line.

  Each evaluation lies in a fixed compact interval, again by #xr("wire-box"). A pointwise limit has the same distances, the same homogeneity and the same modular monotonicity. At any list of positive diameter the scale of the spectral point is recovered from the common binary label and is bounded away from zero. Hence the spectral condition passes to limits as in #xr("spectral-geodesic"). This proves compactness in the product topology, even as a subspace of the larger space of all values in the archive.

  To obtain a minimal member, enumerate the tensors on numbered alphabets at positions with rational coordinates as $U_i$, $i>=1$. Let $B_i$ be any finite upper bound from #xr("wire-box") or zero for a zero tensor. Minimize the continuous function
  $ Psi mapsto sum_(i>=1) 2^(-i) frac(Psi(U_i),1+B_i) $
  on $K$. Transport makes the countable list separating, so strict pointwise improvement anywhere strictly decreases the function. The resulting minimum is minimal. This argument does not prove uniqueness.

  For any minimal $Phi$, cover the compact set $Psi(U)<=Phi(U)-epsilon$ by the open sets $Psi(T)>Phi(T)+a$, with $a>0$ and $T$ in the unit disk. A point missed by the cover would satisfy $Psi<=Phi$ by homogeneity, hence equal $Phi$. Take a finite subcover and the smallest of its margins. For an empty exceptional set take the empty list.
]

#source[Compare #raw("M82827.lean") for #raw("Flat"), homogeneity #raw("w735106") and the selected system #raw("w039973"). The last structure also requires a simultaneous lower bound at prime powers. Compact selection alone gives no such uniform estimate.]

#problems[
#exercise([Why a cut does not suffice])[
  Check the three pairing sums for any flattening rank on four sites. Show that their maximum is attained at least twice. For the square explain why a positive combination of logarithms of flattening ranks might still have a unique maximal pairing. Which other test from this chapter or #xr("ch-wires") then needs checking?
]
#exercise([One power of the paired tensor])[
  At the square, show that the exact spectral value of $H_k ⊕ V_k$ is $(2k+g)log 2$ where $g$ is the cost per nat of a label on the four corners. Use a tree through the center to improve the bound $g<=3$. For what $k$ does this already give strict separation?
]
]
