#import "style.typ": *

#let coverfigure() = {
  let primes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
  let last=49
  let step=7.16pt
  let base=22pt
  let gap=9.0pt
  set text(font:display,size:8pt,fill:gray)
  block(width:100%,height:160pt)[
    #for j in range(1,last+1,step:8) {
      let x=base+step*(j - 1)
      place(top+left,dx:x,dy:6pt,line(length:133pt,angle:90deg,stroke:0.42pt+rgb("#c4d4d1")))
      place(top+left,dx:x - 7pt,dy:146pt,box(width:14pt,align(center)[#j]))
    }
    #for (i,p) in primes.enumerate() {
      let y=10pt+gap*i
      place(top+left,dx:0pt,dy:y - 2.55pt,box(width:11pt,align(right)[#p]))
      place(top+left,dx:base - 3.8pt,dy:y,line(length:step*(last - 1)+7.6pt,stroke:0.45pt+rgb("#d9e1e0")))
      for j in range(1,last+1) {
        let x=base+step*(j - 1)
        if calc.rem(j,p - 1)==0 {
          let r=if i < 3 {1.75pt} else {2.15pt}
          place(top+left,dx:x - r,dy:y - r,circle(radius:r,fill:if j==p - 1 {warm} else {green}))
        }
      }
    }
  ]
}

#let fronttitle(title) = block(width:100%,above:0pt,below:14pt,sticky:true)[
  #set par(justify:false)
  #text(font:display,size:24pt,weight:"bold")[#title]
  #v(5pt)
  #line(length:100%,stroke:0.72pt+green)
]

#let frontchapter(title) = {heading(level:1,outlined:false,bookmarked:true,numbering:none)[#title];v(5pt);line(length:100%,stroke:0.72pt+green)}

#let cover() = {
  set par(justify:false)
  set text(font:display)
  uc(size:8.5pt)[Graduate lectures in arithmetic geometry]
  v(8pt)
  line(length:100%,stroke:0.85pt+green)
  v(45pt)
  text(size:41pt,weight:"bold",tracking:-0.48pt)[Absolute Geometry]
  v(7pt)
  text(size:19.5pt,fill:green)[Entropy, schemes and arithmetic]
  v(1fr)
  coverfigure()
  v(4pt)
  text(size:10pt,style:"italic",fill:gray)[
    For each prime $p$, the row marks the integers $r$ for which $t^(r+1)=t$ on $FF_p$. The first point of the row occurs at $p - 1$. #xr("ch-cycles") studies these intersections.
  ]
  v(1fr)
  line(length:100%,stroke:0.7pt+rule)
  v(7pt)
  uc(size:8.1pt)[Working edition]
  h(1fr)
  text(size:10.5pt,fill:gray)[#datetime.today().display("[day] [month repr:long] [year]")]
}

#let tocrow(entry, chapter:false) = {
  let loc=entry.location()
  let n=counter(heading).at(loc)
  let no=if chapter {str(n.first())} else {numbering("1.1",..n)}
  let pg=str(loc.page())
  let fs=if chapter {11.5pt} else {10.3pt}
  set text(font:display,size:fs,fill:if chapter {ink} else {gray},weight:if chapter {"bold"} else {"regular"})
  block(width:100%,above:0pt,below:0pt)[
    #show link:set text(fill:if chapter {ink} else {gray})
    #link(loc)[#box(width:if chapter {23pt} else {43pt},align(right)[#no])#h(7pt)#entry.body#h(6pt)#box(width:1fr,repeat(gap:3pt,text(size:7.5pt,fill:rule)[·]))#h(4pt)#box(width:19pt,align(right)[#pg])]
  ]
}

#let toc()=context {
  set par(justify:false,spacing:0pt,leading:0.37em)
  let cs=chaplist()
  let sections=query(heading.where(level:2)).filter(h=>h.body!=[Exercises])
  let groups=cs.map(ch=>{
    let pt=marker(ch)
    block(breakable:false,width:132mm,above:0pt,below:0pt,inset:(top:10pt))[
      #if pt!=none [
        #line(length:100%,stroke:0.6pt+rule)
        #v(6pt)
        #link(ch.location())[#uc(size:8pt)[Part #pt.at(1)]#h(11pt)#text(font:display,size:13pt,weight:"bold")[#pt.last()]]
        #v(8pt)
      ]
      #tocrow(ch,chapter:true)
      #v(4.4pt)
      #for h in sections.filter(h=>atchap(h.location())==atchap(ch.location())) {
        tocrow(h)
        v(5.1pt)
      }
    ]
  })
  // Keep a chapter and its entries together. Balance the white space
  // across the contents pages by minimizing the sum of squared gaps.
  let heights=groups.map(g=>measure(g).height)
  let costs=(0,)
  let paths=((),)
  for j in range(1,groups.len()+1) {
    let total=0pt
    let best=calc.inf
    let breaks=()
    for i in range(j).rev() {
      total+=heights.at(i)
      let free=(if i==0 {512pt} else {540pt}) - total
      if free < 0pt {break}
      let cost=costs.at(i)+calc.pow(free/1pt,2)
      if cost < best {
        best=cost
        breaks=paths.at(i)+(i,)
      }
    }
    costs.push(best)
    paths.push(breaks)
  }
  let starts=paths.last()
  for (i,g) in groups.enumerate() {
    if i > 0 and i in starts {
      pagebreak()
      block(above:0pt,below:3pt,width:100%)[
        #link(label("contents"))[#uc[Contents]]#h(1fr)#text(font:display,size:10pt,fill:gray,style:"italic")[continued]
      ]
    }
    g
  }
}

#cover()
#pagebreak()
#frontchapter[Contents] <contents>
#toc()
#pagebreak(weak:true)
#frontchapter[Preface] <preface>
#v(9pt)
#intro[Can one form a product of the arithmetic line with itself in which it makes sense to compare two laws of addition? Can one recognize the size of an integer from the ways in which it can serve as the number of alternatives in an experiment? We will study the two questions together.]

The starting point is the substitution of one finite choice into another. When the coefficients are allowed to lie in a ring, this operation remembers the ring. When we retain several ways to read coefficients on the same test object, ordinary schemes acquire an absolute product. Its diagonal has an arithmetic of its own. The small diagram on the title page is a table of intersections on that product.

A second thread begins with the error made by adding multiplicative representatives. To first order the error satisfies the chain rule of information theory. Over the rationals its universal value is a divisor. In positive characteristic the first carry in Witt addition is another reading of the same formula. The point of working universally is that a real entropy, an integral length and a congruence retain different parts of the information.

The geometric constructions in this book are a proposed framework. There is no assertion of a unique field with one element or of a unique enlargement of schemes. Each comparison is a mathematical claim with stated hypotheses. In particular, constructing a square and recovering its intersection numbers do not by themselves give estimates on prime sums or Diophantine heights.

#memo([How to read the results])[
  Theorems and propositions have proofs in the text. A *classical theorem* is invoked from the literature. A *preprint theorem* is an input from a recent manuscript, identified where used. A #text(fill:warm,weight:"bold")[source theorem] states a mathematical input drawn from the arithmetic archive. Where it is used, we specify the input and distinguish a deduction from it from a proof of the input itself. The chapters on applications depend on such estimates.
]

Two comparisons will guide the applications. For abc, a logarithmic Kodaira–Spencer map measures variation of a four-pointed line. The arithmetic substitute is a sequence of sections with the same contact bounds and a limiting degree of two. A global vanishing theorem completes the comparison. For the Riemann hypothesis, the proof for a curve suggests looking for Frobenius correspondences, a trace formula and a positivity statement controlling the terms left after the main degrees have been removed.

This is a working edition. The comparison with the arithmetic archive is a mathematical reading of its source. No downloaded program was run in preparing this text.

#pagebreak()
#frontchapter[Guide to the text] <reader-guide>
#v(10pt)
#intro[The intended reader knows graduate algebra and the basic language of schemes. Familiarity with elementary algebraic number theory, complex analysis and probability is useful. The constructions with sites, entropy and Witt vectors start from definitions.]

#let route(title,body)=block(width:100%,above:9pt,below:4pt)[
  #set text(size:10.15pt)
  #set par(leading:0.43em)
  #text(font:display,size:13pt,weight:"bold",fill:green)[#title]
  #v(1pt)
  #body
]
#route([The absolute product])[
  Begin with #xr("ch-choices") and #xr("ch-charts"). The key test is whether ordinary relative fiber products survive while the terminal object changes. #xr("ch-square") and #xr("ch-cycles") compute opens, morphisms, intersections and local zeta factors.
]
#route([Entropy and the places])[
  Read #xr("sec-markov") and the substitution law, then #xr("sec-monoid-ring") and #xr("sec-universal"). The calculation over the integers in #xr("ch-rules") leads to rigidity in #xr("ch-fisher"). Follow #xr("ch-different") through #xr("ch-arcs") for the two kinds of places. In #xr("ch-finite") through #xr("ch-jets") we pass from entropy modulo $p$ to congruences of arbitrary depth.
]
#route([From a question to a subspace])[
  #xr("ch-experiments") and #xr("ch-paths") turn entropy into distances on chains. #xr("ch-rank") through #xr("ch-independent") construct linear subspaces and the field of constants from numerical ranks. #xr("ch-filtration") through #xr("ch-extensions") develop the metric geometry of their filtrations.
]
#route([Local and global degrees])[
  Read #xr("ch-volumes") through #xr("ch-reduction") for degrees, integral models and recovery from reductions. #xr("ch-rays") and #xr("ch-contact") compute the first two terms of the separation of local rays. #xr("ch-inverse") through #xr("ch-compatibility") construct a common system of signed observations and residue fields. After a return to probability in #xr("ch-central"), follow #xr("ch-calculus") through #xr("ch-coordinates") to the global height of a rational subspace. In #xr("ch-merge") through #xr("ch-swaps") we use entropy and curvature to bound the effect of simultaneous changes at independent blocks of primes.
]
#route([Bundles on the line])[
  In #xr("ch-bundles") through #xr("ch-variational") integer weights prescribe poles and zeros of sections. For real weights, read #xr("ch-jetmetric") through #xr("ch-optimum") and compare the two solutions in #xr("ch-parabolic"). From #xr("ch-horizontal") through #xr("ch-insertion") we study variation. For the arithmetic of the marked line, start with #xr("ch-discrepancy") or consult the table in #xr("ch-nine").
]
#route([Conventions and references])[
  Rings are commutative with identity. Logarithms are natural unless otherwise specified. Chapter and result references are links. Each printed page number returns to the contents. Source guides use file names relative to the indicated project in the #link("https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html")[arithmetic archive].
]
#pagebreak()
#frontchapter[Hypotheses and deductions] <dependencies>
#v(10pt)
#intro[The book contains several routes from geometry to arithmetic. It is useful to know where these routes meet and which global estimates are needed to complete the arguments.]
#route([What the product gives])[
  The intersection of a power correspondence with the diagonal gives the scheme in #xr("fixed"). Over a finite Galois extension, intersection with the graphs of automorphisms recovers the Frobenius weights in #xr("prime-weights"). The size of a weighted sum of these intersections over varying primes is a further problem.
]
#route([What the linear theory assumes])[
  We impose the simultaneous bound of #xr("arith-rank") on the degrees at all finite primes. The existence of such a rank with Gaussian laws on fair bits is an input. The construction starts in #xr("ch-wires"). The existence of a plane, discussed in #xr("sec-plane-existence"), gives the uniform estimate #xr("uniform-primes"). From this hypothesis #xr("comparison-data") constructs the comparison across characteristics. #xr("global-height") gives an additive height, and #xr("height-sum") compares it with integral intersection indices. The resulting bounds in #xr("nine-results") include the four-point estimate #xr("four-points").
]
#route([Variation and abc])[
  Start with the two divisors in #xr("ch-binary") and #xr("ch-heights"). Compare the Wronskian of #xr("wronskian-abc") with the sections on Witt jets in #xr("ch-variation") and their limiting degree in #xr("limit-degree"). #xr("ch-elimination") and #xr("ch-interpolation") control local operations. To conclude that the resulting sections vanish at arithmetic points we invoke #xr("global-vanishing"). The deduction from this input leads to #xr("abc-log") and #xr("entropy-abc").
]
#route([Positivity and the critical line])[
  In #xr("ch-weil") a sign on a space of correspondences gives the square-root error for curves. Over the integers we invoke the finite estimate #xr("finite-zeta"). #xr("ch-critical") proves #xr("erh") from this estimate, including the exclusion of possible real zeros.
]
#route([The remaining comparison])[
  The global vanishing and finite prime estimates are quoted separately from the archive. Deriving both within the geometry of the preceding chapters is the central problem of the comparison.
]
#counter(heading).update(0)
