#import "style.typ": *

= Logarithmic directions and the product formula <ch-arcs>

#intro[We have seen $log p$ as an entropy, as an arithmetic degree and as a length. In this chapter we recover the weights of the places of a number field from one normalization and functoriality. We then integrate first-order readings to analytic families. This separates two operations that are easily confused, namely a real logarithm of a local absolute value and a logarithm taking values in a local field.]

== Normalized degrees in a tower <sec-degree-tower>

For a number field $K$ of degree $d$, a multiplicative reading with real logarithm means a homomorphism $L_K:K^times arrow.r (RR,+)$. Over $QQ$ the assignment $L_QQ (x)=log abs(x)$ was singled out by the positivity of costs and the size of a fair bit. For a compatible family on all number fields require
$ L_K (x)=L_L (sigma(x)) $
for every field embedding $sigma:K arrow.r L$. This expresses independence of the choice of the field in which a number is presented.

#thm([Extension of the normalized degree],key:"norm-degree")[
  There is a unique compatible family with the prescribed reading on $QQ$. It is given by
  $ L_K (x) = frac(1,d)log abs(Nrm_(K slash QQ)(x))
     = frac(1,d)sum_frak(p) v_frak(p) (x) log Nrm frak(p)
     = frac(1,d)sum_(sigma:K arrow.r CC) log abs(sigma(x)). $
]

#proof[
  Choose a finite normal extension containing all the conjugates. Apply its reading to their product. Each of the $d$ terms has value $L_K (x)$, while the product is the rational norm. This forces the formula, and transitivity of the norm gives compatibility. The finite sum follows by factoring the principal fractional ideal of $x$, and the Archimedean sum by taking the ordinary absolute value of the product of conjugates.
]

For a divisor $D=sum n_frak(p) [frak(p)]$ on $Spec ox_K$ set
$ cdeg_K D = frac(1,d)sum_frak(p) n_frak(p) log Nrm frak(p). $
This extends the degree on principal divisors. On passing from $K$ to $L$, pullback multiplies a coefficient by each ramification index above it. Residue degrees multiply the logarithms of the norms. Hence $sum e f=[L:K]$ proves invariance of the normalized degree. The unnormalized degree used for intersections over $ZZ$ is $d cdeg_K$.

#cor([Uniform observations in towers],key:"tower-size")[
  For a nonzero prime $frak(p)$ of $ox_K$, the uniform law on $ox_K slash frak(p)^n$ has entropy $n log Nrm frak(p)$. Over a rational prime $p$, the sum of the entropies at the exponents $n e_frak(p)$ over all $frak(p)|p$ is $d n log p$.
]

#proof[
  The successive quotients of the $frak(p)$-adic filtration are one-dimensional over the residue field. Use #xr("lengths") or the chain rule on the successive uniform fibers. The second assertion follows from $sum e f=d$.
]

The use of all embeddings in #xr("norm-degree") matters. A single embedding into the reals gives a different kind of datum, an ordering and real weights for choices. If an individual embedding is used, #xr("fisher-classification") determines the unique positive normalized rule for its ordered number field.

== Local logarithms <sec-local-logs>

At a finite place put $lambda_frak(p) (x)=-v_frak(p) (x) log Nrm frak(p)$. For each complex embedding, including the real ones, put $lambda_sigma (x)=log abs(sigma(x))$. Count conjugate complex embeddings separately. Then
$ sum_frak(p) lambda_frak(p) (x)+sum_sigma lambda_sigma (x)=0. $
This is the product formula with the local multiplicities already included. In particular $lambda_frak(p) (p)=-e_frak(p) f_frak(p) log p$, while the normalized absolute value on $K_frak(p)$ restricts to $abs(p)_p=p^(-1)$.

#prop([Balance of local costs],key:"balance")[
  Fix a single coefficient embedding $tau:K arrow.r CC$. Each real logarithm $lambda_v$ gives a complex cost
  $ E_(v,tau)(a) = -sum_(a_i!=0) tau(a_i) lambda_v (a_i). $
  For each choice, $sum_v E_(v,tau)(a)=0$. The coefficients in this equality are read through the same $tau$ at every place.
]

#proof[
  The function $x |-> tau(x)lambda_v (x)$ satisfies the product rule for the $K$-action through $tau$. Sum the product formula over the entries with these fixed coefficients. The finite-place sum has finite support.
]

#ex([The two logarithms at a finite place])[
  For $x in QQ_p^times$ the real homomorphism $x |-> -v_p (x)log p$ vanishes on every unit. The $p$-adic logarithm with $log_p p=0$ has the opposite behavior on principal units and the chosen uniformizer. For a rational probability vector $a$ the real Archimedean cost is Shannon entropy. At a finite prime the real cost can have either sign. For example $a=(2 slash 3,1 slash 3)$ gives $2 log 2 slash 3$ at $2$ and $-log 3$ at $3$.
]

#prop([Continuous real readings],key:"local-log-char")[
  On $RR^times$ or $CC^times$ a continuous real homomorphism is a multiple of $log abs(x)$. On the multiplicative group of a non-Archimedean local field it is a multiple of the discrete valuation.
]

#proof[
  The compact subgroup of elements of absolute value one maps to a compact subgroup of $RR$ and hence to zero. For an Archimedean field the quotient is the positive reals under multiplication, and continuous additive functions after applying the logarithm are linear. In the other case the quotient is the infinite cyclic group.
]

== Analytic arcs in the measured tower <sec-analytic-arcs>

Let $k$ be a characteristic-zero field and $E$ a characteristic-zero extension. The ratio of a multiplicative lift of $x in k^times$ into $E[epsilon] slash epsilon^2$ to $x$ itself has the form $1+epsilon ell(x)$. Multiplicativity is equivalent to additivity of $ell$ on the multiplicative group. More generally, for a nilpotent ideal $N$ in a commutative $E$-algebra, the finite logarithm and exponential series identify $1+N$ and $(N,+)$. Therefore
$ Hom_"groups"(k^times,N) arrow.r braces("multiplicative lifts into " E+N), quad
  ell |-> (x |-> x exp(ell(x))) $
is a bijection for lifts of the specified coefficient inclusion modulo $N$. Put the value at zero equal to zero.

For $k=QQ$ this is an explicit formal chart at the measured diagonal. The sign has fixed image $-1$ and the values on all primes are free. The multiplication of the ratios of readings endows the chart with a formal group law, linearized by the logarithm. Every direction assigns a value to every prime. A single rational choice uses only finitely many of them.

#thm([Integration of a logarithmic direction],key:"integrate")[
  Given a homomorphism $ell:k^times arrow.r (E,+)$, the formal prescription
  $ T_x |-> x exp(z ell(x)) quad (x!=0), quad T_0 |-> 0 $
  gives compatible points at every order of the measured tower for $Spec k$ on the moving side. For a choice $a$ put
  $ D_a (z)=1-sum_(a_i!=0) a_i exp(z ell(a_i)). $
  Then $D_a (0)=0$ and $D'_a (0)$ is the cost of the corresponding tangent. Before differentiation, substitution satisfies
  $ D_(a(b_i))(z)=D_a (z)+sum_(a_i!=0) a_i exp(z ell(a_i))D_(b_i)(z). $
]

#proof[
  The prescription is multiplicative and reduces to the coefficient inclusion. Thus $I_k$ maps into $(z)$ and the quotient modulo $z^m$ factors through the $m$-th stage. The last identity is obtained by inserting and subtracting the outer total. Its derivative gives the ordinary chain rule because the inner defects vanish at zero.
]

For the usual real reading of a rational choice,
$ D_a (z)=1-sum_(a_i!=0) a_i abs(a_i)^z. $
This is entire in the complex parameter $z$. For a nonnegative law its derivative at zero is entropy. For odd $j$ the value at $z=j-1$ uses precisely the power $a_i^j$ even for signed weights. For even $j$ it uses a sign-preserving power, in agreement with the parity issue in #xr("realized-powers").

#ex([Uniform orders and the variance of surprise])[
  At $U_n$ the function is $1-n^(-z)$. For arbitrary positive $a$, set $L(z)=log(1-D_a (z))$ near zero, choosing $L(0)=0$. If $S$ is the random variable $-log a_i$ with probabilities $a_i$, then
  $ -L'(0)=bb(E) S=H(a), quad L''(0)=bb(E)(S^2)-(bb(E)S)^2. $
  This variance is the variance of the information in one draw. The Gaussian variance encountered in the arithmetic rank construction will instead be $H(a)$ itself, even for uniform laws.
]

== The $p$-adic parameter disc <sec-p-arc>

For a finite extension $K slash QQ_p$ take a continuous additive-group-valued homomorphism $ell:K^times arrow.r K$. It is bounded on all of $K^times$. Indeed $ell(pi^n u)=n ell(pi)+ell(u)$, and the units are compact while $abs(n)_p<=1$ for all integers $n$. Thus for all sufficiently small $z$ every series in #xr("integrate") converges on the same disc. With $v_p (p)=1$, it suffices that
$ v_p (z)+inf_(x in K^times) v_p (ell(x))>1 slash (p-1). $
Each certificate of a finite family of weights is then an analytic function on that disc. In particular the logarithms of #xr("recover-log") integrate to analytic readings with integral first-order total defect on $ox_K$.

#prop([Two coordinates over $QQ_p$],key:"two-padic")[
  Each continuous $ell:QQ_p^times arrow.r QQ_p$ is uniquely
  $ ell(x)=b v_p (x)+a log_p (x), quad a,b in QQ_p, $
  where $log_p (p)=0$ and $log_p$ kills the roots of unity. The convention means the usual logarithm on $1+p ZZ_p$ for odd $p$ and on $1+4 ZZ_2$ at two.
]

#proof[
  Evaluate at $p$ to find $b$. The torsion in the unit group is killed. On the indicated subgroup the logarithm carries multiplication to addition and is an isomorphism onto $p ZZ_p$ or $4 ZZ_2$ respectively, by the convergent inverse series. Every continuous additive map from either lattice to $QQ_p$ is scalar multiplication by density of integer multiples of its generator.
]

The first coordinate measures displacement of powers of the uniformizer. The second measures the variation of units, which absolute value alone cannot see. For a finite extension $K$ the same proof on a deep group of principal units replaces $a$ by a $QQ_p$-linear endomorphism of $K$.

#exercises()

#exercise([Two global weights])[
  On $QQ(sqrt(2))$ compute both real logarithms of $1+sqrt(2)$, and the sum of all finite logarithms. Show that compatibility under both embeddings rules out retaining just one of the two real logarithms as the normalized global reading.
]

#exercise([Independent samples])[
  Show that $1-D_(a tensor b)=(1-D_a)(1-D_b)$ for independent choices. Deduce additivity of all the derivatives of $L$ at zero, and give a uniform example for which the second derivative vanishes but the first does not.
]

#exercise([A principal unit])[
  For odd $p$ take $ell(x)=log_p (x) slash p$ on $QQ_p^times$. Show that $ell(1+p)$ is a unit. Determine a common disc of convergence of the exponential readings for all nonzero rational inputs.
]
