#import "style.typ": *
#let err=math.op("E")
#let arch=math.op("A")
#let budget=$cal(B)$

= Evaluating all twists at once <ch-evaluation>

#intro[Evaluating a homogeneous form of degree $d$ at a primitive integral pair has a real cost proportional to $d$ times the height of the pair. The kernel of evaluation is multiplication by the linear form vanishing there. That multiplication has a cost of its own, which can be subtracted. The resulting sum over all twists detects the second moment of the slope law with its exact coefficient.]

== The sum of the indices <sec-eval-height>

Use the integral data of #xr("sec-section-height"). We assume $m>=1$ and $P=(a:b)$ unmarked with primitive integral coordinates. Write
$ l=ht(P), quad Y=Y_P, quad U_e=U_e (P), quad
  g_e=ev_P: A_e arrow.r U_e. $
The maps use numerators and the displayed pair of coordinates. For a modification $nu$ define
$ tau_p^nu (P)=sum_(e=1)^(2m) I_p^nu (g_e,A_e), quad
  tau^nu (P)=sum_p tau_p^nu (P) log p. $
These are nonnegative by #xr("model-index"). They measure the failures of the evaluation maps to be surjective on the chosen integral models of their images. We omit $nu$ in the original model.

#prop([A telescoping estimate],key:"eval-telescope")[
  With $h_e=r(A_e)$ and $q_e=r(U_e)$,
  $ D_nu (Y)+tau^nu (P)
     <= h_nu (A_(2m))-l sum_(e=1)^(2m) h_(e-1)
        +sum_(e=1)^(2m) err(g_e,A_e) +2m^2 log(2m). $
]

#proof[
  By #xr("successive-eval") the kernel is $ell_P A_(e-1)$, where $ell_P=b X-a Y$. Use #xr("error-chain") to write
  $ h_nu (U_e)+I^nu (g_e,A_e)
       =h_nu (A_e)-h_nu (ell_P A_(e-1))+err(g_e,A_e). $
  From #xr("primitive-multiply"),
  $ h_nu (ell_P A_(e-1))>=h_nu (A_(e-1))+l h_(e-1)-(e-1)log e. $
  For $e=1$ this is the equality for zero spaces. Sum, using $h_nu (A_0)=0$, $D_nu (Y)=sum_(e=1)^(2m) h_nu (U_e)$ and $sum_(e=1)^(2m)(e-1)<2m^2$.
]

The distinction between the height $h_nu (A_e)$ and the rank $h_e$ is particularly important here. The heights cancel except at the last twist. The ranks occur at every twist.

#thm([Ordinary evaluation],key:"eval-basic")[
  For any modification $nu$,
  $ D_nu (Y)+tau^nu (P)
    <= h_nu (A_(2m))+(m^2-norm(Y)^2)l+6m^2 log(2m). $
  Consequently,
  $ D_nu (Y)+tau^nu (P)
    <= budget_nu+(m^2-norm(Y)^2)l+16m^2 log(2H m). $
]

#proof[
  The evaluation row has $e$ coefficients bounded in absolute value by $exp((e-1)l)$. By the row bound,
  $ err(g_e,A_e)<=(e-1)q_e l+log(e+1). $
  The logarithms contribute at most $4m log(2m)$. The coefficient of $l$ after #xr("eval-telescope") is
  $ sum_(e=1)^(2m) ((e-1)q_e-h_(e-1))=m^2-norm(Y)^2 $
  by #xr("moment-identity"). Finally use #xr("section-height") at $e=2m$, where the image is full and the modified index is nonnegative.
]

#cor([Height of the ordinary output],key:"ordinary-height")[
  In particular
  $ D(Y) <=sum_v D(Z_v)+m^2 ht(P)+16m^2 log(2H m). $
  When $P=(0:1)$ is unmarked the stronger bound
  $ sum_p tau_p (P) log p <=sum_v D(Z_v)+16m^2 log(2H m) $
  holds as well.
]

#proof[
  In the original model both terms on the left of #xr("eval-basic") are nonnegative, and $l=0$ at the specified point.
]

#ex([A family with constant weights])[
  If all modifications at the marks are scalar of weights $R_v$, their sum is $m$ and $A_e=W^e$. The quadratic coefficient vanishes. The row at a primitive pair is surjective integrally in every degree, so the indices also vanish. At the other extreme the trivial bundle with all weights zero has $norm(Y)=0$. The term $m^2 l$ can then pay for the common numerator factor $Q$ vanishing at the marks.
]

== A point close to zero at the real place <sec-arch-evaluation>

Assume the frame at a distinguished mark $v_0$ is the identity and $abs(a)<abs(b)$. Necessarily $a!=0$. In this section put
$ Z=Z_(v_0), quad R=R_(v_0), quad
  x=b slash a, quad lambda=log abs(x), quad mu_Z=av(Z). $
The local parameter at the mark is $X slash Y$, so the evaluated parameter is $1 slash x$. We will use the row $f_x$ of #xr("sec-laurent").

#lem([A bounded change of variables],key:"arch-factor")[
  In every index $e>=1$ one has
  $ err(g_e,A_e) <= & q_e ((e-1)l-R lambda) \
         &+ e_x (U_e;Z,R)+(2R+1)log(e+2). $
]

#proof[
  Write $s=sum_(j=0)^(e-1) s_j X^j Y^(e-1-j)$, setting all further $s_j$ equal to zero. Send the tuple to Laurent coordinates by the map $alpha$ given by
  $ (alpha s)_(R-j)&=s_j quad (0<=j<2R), \
     (alpha s)_(-R)&=sum_(2R<=j<e) x^(2R-j)s_j. $
  The first rows satisfy the required conditions because the frame is the identity. The last coordinate is unrestricted. The entries have absolute value at most one, and
  $ alpha A_e subset.eq S(Z,R), quad
    g_e=b^(e-1) x^(-R) f_x alpha. $
  Indeed the contribution of $s_j$ is $b^(e-1)x^(-j)s_j$ in both ranges. Apply #xr("target-error") with target restricted to $U_e$, using #xr("map-comparison") with entry bound one. Scaling the composite costs its image rank times the logarithm of the absolute scalar. Here $log abs(b)=l$.
]

#thm([Evaluation with real contact],key:"eval-arch")[
  In the above situation,
  $ D_nu (Y)+tau^nu (P) <= & h_nu (A_(2m))+(m^2-norm(Y)^2)l \
      &-(m+mu)(R-mu_Z)lambda \
      &+arch_x (Y,Z;m,R)+14m^2 log(2m). $
]

#proof[
  Insert #xr("arch-factor") in #xr("eval-telescope"). The coefficient of $l$ is as before. By #xr("sec-arch-term") and the sum of the cut ranks,
  $ sum_(e=1)^(2m) e_x (U_e;Z,R)
     =arch_x (Y,Z;m,R)+(m+mu) mu_Z lambda. $
  Combine this with $-R lambda sum_e q_e$. The remaining cost is at most $2m^2 log(2m)+2m(2m+1)log(2m+2)<=14m^2 log(2m)$.
]

The coefficient $(m+mu)(R-mu_Z)$ will occur again at every prime dividing $a$. The identity $lambda=l-log abs(a)$ then puts the real and finite contributions on the same scale.

#source[The first inequality of #xr("ordinary-height") gives #raw("M69642.w279483") of project 11. Compare #raw("M17863.w698532"). The two evaluations retaining the indices are the real part of #raw("M51952.w719626"). Compare #raw("M17863.w050809") and the summation in #raw("M51952") and its imports.]

#problems[
#exercise([The common factor])[
  With $Z_v=0$ for all $v$, compute $tau_p (P)$ in terms of the valuations of $u_v (P)$. Track the factor $Q$ through the section spaces before evaluating.
]

#exercise([Separate extrema])[
  Choose a primitive integral pair with both coordinates nonzero. For a scalar input at a single mark calculate the coefficient of $l$ by summing $(e-1) q_e-h_(e-1)$ directly. Verify the result for both signs of the scalar weight.
]
]
