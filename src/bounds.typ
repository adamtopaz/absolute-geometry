#import "style.typ": *

= The size of the abc constant <ch-bounds>

#intro[The purpose of an explicit constant here is to describe the dependence on the exponent. Even the first constant is far too large for a numerical search. Keeping the three exponentiations separate helps explain which part of the proof is responsible for each one.]

== A tower estimate <sec-tower>

Write $T_0 (x)=x$ and $T_(l+1) (x)=2^(T_l (x))$. In this chapter $log_2$ denotes the logarithm to base two, while $log$ without a subscript is natural. Continue with the parameters of #xr("sec-abc-size").

#prop([Cost of the degree cutoff],key:"abc-bound-k")[
  For $j>=2$ one has $log_2 k<=48 j n$.
]

#proof[
  Since $h>=6$, we have $40h+177<=2^(h+3)$, first at $h=6$ and then by induction. Using $n=2^h+1<=2^(h+1)$ gives
  $ N=40 n^2 (40h+177), quad N+1<=2^(3h+11). $
  The factorial is at most $(2m)^(2m)$. Since $2n+2<=2^(h+2)$,
  $ log_2 kappa
      <=h+2+3h+11+2m(h+1+3h+11)
      <=(2m+1)(4h+13). $
  Also $r+2<=2^(h+10)$ since $j<=h<=2^h$. Thus the logarithm to base two of $(r+2)^3 (N+1)$ is bounded by $6h+41$, smaller than the last bound for $kappa$. The sum defining $k$ gives
  $ log_2 k <= (2m+1)(4h+13)+3 <=48 j n, $
  using $h<=4j-2$ and $j>=2$.
]

#thm([Cost of global vanishing],key:"abc-bound-B")[
  For the explicit threshold of #xr("sec-abc-size"),
  $ B_j <= T_2 (12j+65). $
]

#proof[
  Put $x=j n$ and use the functions of #xr("sec-explicit-scale"). In this proof $D$ denotes the inner argument in that scale formula, distinct from the degree parameter of the preceding chapter. Inside $U$ we have
  $ c=70(3r+5)<=2^17 j, quad k'=1000 k^8, $
  $ log_2 (2k'+2)<=385x. $
  Indeed the last logarithm is bounded by $12+8 log_2 k$, and $x>=130$. As there are two rounds,
  $ log_2 E<=7700x, quad
    log_2 (D+1)<=1+385x(22c n+40)<2^31 x^2. $

  For $R=R(c n)$ use $log_2 n<=4j$, and hence
  $ floor(log_2 (6c n))+1<=21+5j<=16j, quad R^2<=128j. $
  This gives
  $ log_2 (128 n^3 R^2 (c n)^4)
      <=82+33j<=200x. $
  For clarity, the first inequality adds $7$, $12j$, $7+j$ and $4(17+5j)$. Consequently
  $ log_2 A(c,n,E)
    &<=2+c(4j+2)n^2 dot 128 j + c n dot 31000 x \
    &< 2^27 j x^2+2^32 x^2. $
  Here $4j+2<=5j$ and $31000<2^15$.

  Taking $b=(D+1)A(c,n,E)^2$, we have proved
  $ log_2 b < Lambda:=2^28 x^2 (j+40). $
  Since $n>=65$, we have $v(n)<=117 n$ and $530 v(n)<2^16 n$. Thus
  $ log_2 L(n,b)
    &<2^16 n(200(7+3 Lambda)+200n^2) \
    &<=2^16 n dot 601 Lambda <2^26 n Lambda. $
  In passing through $U$ and the outer square in $cal(B)$ we use $log_2 (y+1)<=1+log_2 y$ for $y>=1$. Including the final addition of two gives
  $ log_2 B_j
    &<=1+2(16+8log_2 k+log_2 L(n,b)+log_2 D) \
    &<2^28 n Lambda=2^56 j^2 (j+40)n^3. $

  The remaining polynomial factor is paid for by the choice of depth. Put $q=floor(j slash 11)$. Since $q+1<=2^q$,
  $ j^2 (j+40)<=11^2 dot 51 (q+1)^3 <2^(13+3q). $
  Also $n^3<2 dot 2^(3h)=2^(12j-3q-5)$, since $2^h>=64$. Multiplying gives $log_2 B_j<2^(12j+64)$, with room to spare.
]

The depth $n$ is exponential in $j$, imposed by the harmonic sum of #xr("gibbs-estimates"). The degree cutoff already has logarithm of order at most $j n$. Finally the comparison of primes takes place on the logarithmic height scale. Exponentiating to return to the integer $c$ contributes the last level of the tower.

#ex([The first degree cutoffs])[
  For the first three parameters the table gives the length of the Witt vector and the number of binary digits needed to write $k$. These entries can be calculated by ordinary integer multiplication from #xr("sec-abc-size"), long before evaluating $cal(B)$.

  #align(center, table(columns:4,align:right,inset:(x:8pt,y:4pt),stroke:none,
    table.hline(stroke:0.6pt+rule), [$j$],[$n$],[$1+floor(log_2 k)$],[$48j n$],
    table.hline(stroke:0.4pt+rule),
    [2],[65],[4 089],[6 240],
    [3],[1 025],[90 278],[147 600],
    [4],[16 385],[1 848 346],[3 145 920],
    table.hline(stroke:0.6pt+rule)))
]

== Two explicit forms <sec-abc-explicit>

#thm([An effective rational inequality],key:"abc-explicit")[
  Assume #xr("global-vanishing") with the stated threshold. For every integer $u>=0$ and coprime positive $a,b$ with $a+b=c$ one has
  $ c <= T_3 (12u+90) rad(a b c)^(1+1 slash (u+1)). $
]

#proof[
  Take $j=u+2$ in #xr("abc-log"). Above the threshold the factor involving the radical alone is sufficient. Below it,
  $ c<exp(B_j)<=exp(T_2 (12u+89))<=T_3 (12u+90), $
  since $T_2 (s+1)=T_2 (s)^2$ and $1 slash log 2<2$.
]

#cor([An error decreasing with height],key:"abc-logloglog")[
  Under the same input suppose $c>=4$ and $L=log_2 log_2 log_2 c>78$. Then
  $ log c-log rad(a b c) <= frac(12 log c,L-78). $
]

#proof[
  Put $j=floor((L-66) slash 12)$. Then $j>(L-78) slash 12$. For $j<=1$ the stated bound follows from $rad(a b c)>=1$. Otherwise $12j+65<=L-1$, whence
  $ log c=(log 2)T_2 (L)>T_2 (L-1)>=B_j. $
  Apply #xr("abc-log") and use the lower bound on $j$.
]

#source[These are the rational statements #raw("M23522.w773498") and #raw("M23522.w704086") in project 11. The recursive tower is #raw("M26075.w719260"). Compare the estimates #raw("M58480.w336478") and #raw("M74499.w410714"). The calculation here bounds the explicit functions of the global input directly.]

#problems[
#exercise([Inverting the parameter])[
  For a specified rational $eps>0$, turn #xr("abc-explicit") into an algorithm for an integer constant $K_eps$. Explain why computability by itself says little about the feasibility of listing exceptional triples.
]

#exercise([Which exponent matters?])[
  Replace $k$ by $k^a$ for a fixed positive integer $a$. Show that the coefficient of $u$ in the top argument of the tower can be kept equal to twelve if its additive constant is allowed to depend on $a$.
]

#exercise([A prime power near a power])[
  Given $d>=2$, deduce a lower bound for the radical of $x^d-1$ in terms of $x$ for $x>=2$. Use the height-dependent form and compare the exponents obtained when $x$ is prime and when $x$ is a power of two.
]
]
