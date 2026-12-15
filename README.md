# Absolute Geometry
### Entropy, schemes and arithmetic

[**Read the textbook (PDF)**](absolute-geometry.pdf) · [Download the PDF](https://raw.githubusercontent.com/adamtopaz/absolute-geometry/main/absolute-geometry.pdf) · [Typst source](src/book.typ)

What should the product of two copies of $\operatorname{Spec}\mathbb Z$ over an absolute base remember? This graduate text begins with substitution of finite choices and builds a category of geometric objects in which one can ask this question. Two themes run through the book. The defect of additivity of multiplicative representatives produces entropy, divisors and Witt carries. Filtrations of information lead to linear questions, real ranks and degrees at the places of a number field.

The [comparison at all primes](src/compatibility.typ) starts from an arithmetic rank on fair bits. A [Gaussian probability space on each block](src/central.typ) allows conditioning before or after reduction. The [global height of a linear subspace](src/additive.typ) comes from [ordered rational directions](src/directions.typ) and [weighted inequalities](src/weighted.typ). The [comparison with Plücker heights](src/coordinates.typ) leads to an entropy bound for sums and intersections. Integrating this inequality over the [cuts of two filtrations](src/merge.typ) gives an estimate in terms of [standard deviations](src/tails.typ). This leads to an inequality for [independent modifications at primes](src/swaps.typ).

The [bundles on the projective line](src/bundles.typ) turn filtrations into orders of poles and zeros. The [slope distribution](src/splitting.typ) and [extensions over the marks](src/saturation.typ) have a [variational characterization](src/variational.typ) using jets and the degree of a moving subspace. A [construction over the function field](src/systems.typ) leads to [real-weighted data](src/optimum.typ). In the [three-point example](src/parabolic.typ) one can see precisely how passing to the perfect line changes the slopes. The [logarithmic second fundamental form](src/horizontal.typ) controls variation. A [bound for all derivatives](src/crossing.typ) leads to an [exact formula for inserting new points](src/insertion.typ).

How does this line behave over the integers? The [discrepancy of a linear map](src/discrepancy.typ) separates finite indices from the real cost of [Laurent evaluation](src/laurent.typ). The [extra sections modulo a prime](src/sectionheight.typ) count the increase in the second moment of the slopes. A [three-line example](src/marked.typ) shows why reduction at a mark needs a separate argument. [Evaluation in all twists](src/evaluation.typ) relates the height of the output filtration to the second moment. The [contact formula](src/balance.typ) explains how this becomes a variance. The [nearby point estimate](src/nearby.typ) uses the full jet of a moving subspace. Imposing [one further condition](src/constraints.typ) gives the [four-point inequality](src/fourpoints.typ) and a [variance cancellation for a single question](src/testing.typ). The [table of nine estimates](src/nine.typ) matches these results with the arithmetic source. Their derivation here assumes an arithmetic rank on fair bits with the stated Gaussian calibration.

The [cost of a shared index](src/wires.typ) introduces the spectral approach to constructing this rank. Moving an index gives a metric, and sharing the index among several locations gives a measure of the whole configuration. The [comparison modulo integers](src/modular.typ) permits simultaneous errors at two different scales and leads to a second asymptotic spectrum. The [convexity theorem](src/moving.typ) allows arbitrary correlations in the choices of endpoints. A [polynomial pairing](src/kernel.typ) explains why squared lengths appear. The [tangent construction](src/tangent.typ) gives nonpositive curvature and a criterion for a Euclidean half-plane. The [test for a full plane](src/plane.typ) identifies an external existence theorem in two equivalent forms. One is the four-cycle obstruction of the archive, the other the planar case of [*Arithmetic tensor geometry*, Theorem 5.8](https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=16).

The [price of a common letter](src/perimeter.typ) is half the perimeter of the convex hull times the logarithm of the alphabet size. A [square with four marked points](src/markers.typ) controls all sites in a fine mesh. The [transfer theorem](src/transfer.typ) shows how to share one choice of a construction across many copies without a loss per copy. For [a crossing at finite precision](src/precision.typ), the entropy of the subset of retained copies gives an additive error. Exact congruences preserve the full value at every prime. The [substitution argument](src/substitution.typ) combines congruences into an approximation of every real multiple. A [uniform Liouville inequality](src/liouville.typ) now follows from the plane input. Its precision constant can be chosen before the tensor and the set of primes. The comparison with the arithmetic source is at the end of that chapter.

[Weighting the letters](src/types.typ) turns the value of a tensor into a convex function. Its supporting vectors are lists of probability laws. On two legs the function can be calculated by finding the highest scoring nonzero minor in each size. A [sharp conditioning inequality](src/samples.typ) controls the use of lists with prescribed outcome counts, including rounding and products over a common base. For [two flags across a strip](src/trapezoids.typ), the slanted side of a trapezoid accounts for the metric on a chain. Joining strips gives an upper bound for arbitrary flags. The [rank of a matrix with labels](src/tagged.typ) uses a flag and a height for each row and column. Independent products of experiments give Kronecker products of matrices and multiply this rank. [Euclidean families](src/apartments.typ) allow signed levels and include the flags of a probability tree.

[Common coordinates for observations](src/information.typ) gives a test for when the entropy of the largest common reading is a positive semidefinite kernel. The lattice must be distributive and each pair conditionally independent over its common reading. When this holds, the same coordinates represent every matrix rank on the lattice. Two fair bits and their parity illustrate why independence of pairs alone is insufficient.

[Realizing labeled ranks](src/relative.typ) gives two increasing families of actual subspaces, a dimension on finite intervals and a description of their duals. [Interpolating two subspaces](src/interior.typ) uses a sort in a modular lattice to bound the integral of the error made by taking an intersection in a quotient. [Cuts along a ray](src/raycuts.typ) recover filtrations from the resulting subspaces. The [moment calculation](src/moments.typ) yields Gaussian pair laws, exponential tilts and commuting projections within each Euclidean family.

The [Gaussian rank formula](src/gaussian.typ) proves uniqueness of matrix ranks in a Euclidean family. A single Gaussian vector shifts the heights on both lists. Ordinary ranks of submatrices selected by these heights determine the answer. On a distributive lattice with modular entropy this calculation removes dependence on the choice of spectral plane and limiting filter. [The geometry of normal shifts](src/shift.typ) identifies the dimension of an overlap with a testing probability and computes relative entropy and Fisher information. On the same class of lattices, [a random basis](src/random-bases.typ) gives explicit local degrees and an entropy correction to the adelic bound.

A [single system of filtrations](src/passage.typ) combines all positive flags over the experiment site. The reduction to images and inverse images describes how to check independence after eliminating auxiliary variables.

The PDF has a linked table of contents, cross-references and exercises. Click a page number to return to the contents. A background in graduate algebra and schemes is useful.

## Status and sources

This is a working research text written with AI assistance. Its proposed geometry and proofs are subject to revision. The book separates arguments given in the text, classical results and results quoted from the [Alpöge–Anonymous–Claude arithmetic source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). Source guides identify the relevant Lean files. [Andrew Sutherland’s verification report](https://math.mit.edu/~drew/alpoge-anon-claude/) concerns the published Lean statements. The mathematical exposition and its comparisons in this book have not been formally verified. Two applications show where the global inputs are used.

- The [rational abc inequality](src/abc.typ) follows from a [global vanishing theorem on Witt jets](src/vanishing.typ). The book develops the [Kodaira–Spencer comparison](src/kodaira.typ), [limiting degree of the linear systems](src/counting.typ), [elimination](src/elimination.typ) and [two rounds of equations](src/certificate.typ) used in the deduction.
- The [deduction concerning the critical line](src/critical.typ) uses a finite arithmetic estimate on prime sums. The [curve case](src/weil.typ) supplies a geometric comparison.

The source archive is not required to read or build the book.

## Build the PDF

For a quick build with Typst, run the following from the repository root.

```sh
typst compile src/book.typ absolute-geometry.pdf
```

For the edition in this repository, use Python 3.10 or newer in a virtual environment. The build uses Typst's bundled fonts and the date in [EDITION](EDITION).

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 build.py
```

To compare a fresh compilation with the checked-in PDF without changing the file, run `python3 build.py --check`. The source entry point is [src/book.typ](src/book.typ). Chapter order is given by its includes. [src/style.typ](src/style.typ), [src/parts.typ](src/parts.typ) and [src/front.typ](src/front.typ) control the page design, part divisions and front matter.
