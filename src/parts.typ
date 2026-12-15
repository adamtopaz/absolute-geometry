#let partition = (
  ("ch-choices","I","Schemes over an absolute base"),
  ("ch-formal","II","The geometry of the chain rule"),
  ("ch-places","III","Places and infinitesimal neighborhoods"),
  ("ch-binary","IV","Heights and configurations"),
  ("ch-experiments","V","The geometry of information"),
  ("ch-volumes","VI","Arithmetic degrees and reduction"),
  ("ch-calculus","VII","Heights of linear subspaces"),
  ("ch-bundles","VIII","Bundles on the projective line"),
  ("ch-discrepancy","IX","Arithmetic of the marked line"),
  ("ch-wires","X","Geometry of tensor comparison"),
  ("ch-types","XI","From tensors to filtrations"),
  ("ch-variation","XII","Diophantine inequalities"),
  ("ch-weil","XIII","Prime sums and the critical line"),
)
#let chapname(h)=if h.has("label") {str(h.label)} else {""}
#let marker(h)=partition.find(p=>p.first()==chapname(h))
#let chaplist()=query(heading.where(level:1)).filter(h=>h.numbering!=none)
#let activepart(h)={
  let cs=chaplist().filter(k=>k.location().page()<=h.location().page())
  let starts=cs.map(marker).filter(p=>p!=none)
  if starts.len()>0 {starts.last()}
}
