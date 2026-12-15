#import "symbols.typ": *
#import "parts.typ": *
#let ink = rgb("#18232c")
#let green = rgb("#005852")
#let gray = rgb("#445b63")
#let rule = rgb("#aec6c3")
#let warm = rgb("#803e1f")
#let display = "Libertinus Serif"
#let face = "New Computer Modern"
#let ui = "DejaVu Sans"
#let uc(body, size:8pt, fill:green) = text(font:display, size:size, fill:fill, weight:"bold", tracking:1.15pt, upper(body))
#let thm-counter=counter("result")
#let ex-counter=counter("exercise")
#let atchap(loc)=counter(heading).at(loc).first()
#let there(key)=query(label(key)).first().location()
#let atnum(loc) = str(atchap(loc))+"."+str(thm-counter.at(loc).first())
#let num(key) = context link(there(key))[#atnum(there(key))]
#let xr(key) = context {
  let target = query(label(key)).first()
  let loc = target.location()
  if target.func()==heading {
    let depth = target.level
    let kind = if depth==1 {"Chapter"} else {"§"}
    link(loc)[#kind#h(0.24em)#numbering("1.1.1", ..counter(heading).at(loc))]
  } else {
    link(loc)[#target.value~#atnum(loc)]
  }
}
#let pg(key) = context link(there(key))[#counter(page).at(there(key)).first()]
#let mark(key,kind) = if key!=none [#metadata(kind)#label(key)]
#let intro(body)=block(above:0pt,below:12pt)[
  #set text(font:display,fill:gray,size:11.8pt)
  #set par(leading:0.56em,justify:true)
  #body
]
#let stmt(kind, name, b, key:none, main:false, cite:false) = {
  let col=if cite {warm} else if main {green} else {ink}
  block(above:13pt,below:10pt,width:100%,breakable:true)[
    #thm-counter.step()#mark(key,kind)#text(weight:"bold",fill:col)[#kind~#context atnum(here())#if name==none [.] else [#h(0.25em) (#name).]]#h(0.32em)#b
  ]
}
#let defn(name, b, key:none) = stmt("Definition", name, b, key:key)
#let lem(name, b, key:none) = stmt("Lemma", name, b, key:key, main:true)
#let prop(name, b, key:none) = stmt("Proposition", name, b, key:key, main:true)
#let thm(name, b, key:none) = stmt("Theorem", name, b, key:key, main:true)
#let imp(name, b, key:none) = stmt("Source theorem", name, b, key:key, cite:true)
#let paper(name, b, key:none) = stmt("Preprint theorem", name, b, key:key, cite:true)
#let ext(name, b, key:none) = stmt("Classical theorem", name, b, key:key, cite:true)
#let cor(name, b, key:none) = stmt("Corollary", name, b, key:key, main:true)
#let ex(name, b, key:none) = stmt("Example", name, b, key:key)
#let rem(name, b, key:none) = stmt("Remark", name, b, key:key)
#let proof(b, what:[Proof])=block(above:9pt,below:12pt,width:100%,breakable:true)[
  #emph[#what.]#h(0.28em)#b#h(1fr)#box(stroke:0.65pt+green,width:0.64em,height:0.64em)
]
#let exercises()=[
  == Exercises
]
#let problems(body)=block(breakable:false,width:100%,above:18pt)[
  #exercises()
  #body
]
#let exercise(name,b,key:none) = block(above:8pt,below:6pt,width:100%,breakable:false)[
  #ex-counter.step()#text(fill:green,weight:"bold")[#context str(atchap(here())).#context ex-counter.display("1")]#h(0.6em)#if name!=none [*#name.* ]#b
]
#let source(b)=block(above:10pt,below:9pt,width:100%,stroke:(left:0.65pt+rule),inset:(left:9pt,top:1pt,bottom:1pt))[
  #set text(font:display,size:10.1pt,fill:gray)
  #set par(leading:0.53em,justify:false)
  #text(fill:warm,weight:"bold")[Source guide.] #b
]
#let remark(b)=block(above:9pt,below:9pt,width:100%)[
  #text(fill:green,weight:"bold")[Remark.] #b
]
#let memo(title, b)=block(above:10pt,below:10pt,width:100%,stroke:(top:0.6pt+rule,bottom:0.6pt+rule),inset:(y:8pt))[
  #text(fill:green,weight:"bold")[#title.] #b
]
#let head()=context {
  let p = counter(page).get().first()
  let chapters=chaplist().filter(h=>h.location().page()<=p)
  if chapters.len()>0 {
    let ch=chapters.last()
    if ch.location().page()!=p {
      set text(size:9pt,font:display,fill:gray)
      if calc.odd(p) {
        let sections = query(heading.where(level:2)).filter(h=>h.location().page()<=p)
        let active=sections.filter(s=>s.location().page() < p or s.location().position().y < 100pt)
        let sec=if active.len()>0 and atchap(active.last().location())==atchap(ch.location()) {active.last()} else {ch}
        [#h(1fr)#emph[#sec.body]#h(1em)#text(fill:green,weight:"bold")[#numbering("1.1",..counter(heading).at(sec.location()))]]
      } else {
        [#text(fill:green,weight:"bold")[#atchap(ch.location())]#h(1em)#ch.body#h(1fr)]
      }
      v(2.5pt)
      line(length:100%,stroke:0.5pt+rule)
    }
  }
}
#let foot()=context {
  let p=counter(page).get().first()
  if p>1 {
    let to=query(label("contents"))
    align(center,text(font:display, size:10pt, fill:gray)[#if to.len()>0 {link(to.first().location())[#p]} else {p}])
  }
}
#let book(body)={
  set document(title:"Absolute Geometry",author:"Graduate Text • Working edition",description:"Entropy, schemes and arithmetic. An approach to absolute geometry through choices and filtrations.")
  set page(width:172mm,height:244mm,margin:(x:20mm,top:22mm,bottom:21mm),
      header:head(),footer:foot(),header-ascent:24%,footer-descent:35%)
  set text(font:face,size:10.85pt,fill:ink,lang:"en")
  set par(leading:0.55em,spacing:0.88em,justify:true)
  set heading(numbering:"1.1.1")
  show raw:set text(font:"DejaVu Sans Mono",size:0.79em)
  show link:set text(fill:green)
  show math.equation.where(block:true):set block(above:9pt,below:9pt)
  show heading.where(level:1): it => {
    pagebreak(weak:true)
    if it.numbering==none {text(font:display,size:23pt,weight:"bold")[#it.body]} else {
    thm-counter.update(0)
    ex-counter.update(0)
    block(above:0pt,below:15pt,width:100%,sticky:true,breakable:false)[
      #context {
        let pt=activepart(it)
        uc[Chapter #atchap(it.location())]
        if pt!=none {h(1fr);text(font:display,size:9.2pt,fill:gray)[#emph[Part #pt.at(1) #h(0.4em) #pt.at(2)]]}
      }
      #v(5pt)
      #set par(justify:false,leading:0.4em)
      #text(font:display,weight:"bold",size:23pt,fill:ink)[#it.body]
      #v(5pt)
      #line(length:100%,stroke:0.72pt+green)
    ]
  }}
  show heading.where(level:2): it=>block(above:18pt,below:10pt,sticky:true,breakable:false)[
    #set par(justify:false)
    #text(font:display,size:15pt,weight:"bold",fill:green)[#context counter(heading).display("1.1")#h(0.65em)#it.body]
  ]
  show heading.where(level:3): it=>block(above:10pt,below:5pt,sticky:true)[
    #set par(justify:false)
    #text(font:display,size:12.4pt,weight:"bold")[#it.body]
  ]
  body
}
