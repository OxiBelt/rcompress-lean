import RCompress.Formats.Container.SpellingFrontier

open RCompress RCompress.Container Placement Joint Joint.Spelling
open RCompress.Container.Stream.Pressure Experiments.Box Wire.Varint.Stream.Terminal

namespace MFrontStudy

def variants (s : Split) : List Spelling :=
  [1,2,9].flatMap fun hx =>
  [1,2,9].flatMap fun row =>
  [1,2,9].flatMap fun len =>
  [1,2,9].flatMap fun rep =>
  [1,2,9].flatMap fun ft =>
  [false,true].map fun report =>
  let put (d : Directory) := 9 :: (expand rep d.repeated ++ d.entries.flatMap
    (fun e => expand row e.ptr ++ expand len e.head.length ++ e.head))
  let total := hx+(put (Placement.shifted s.template 0)).length
  let d := Placement.shifted s.template total
  let predicted := Builder.ptr (s.front++s.back) + total + ft + (1+2*ft)
  let f := Footer.mk (if report then predicted else 0) s.pos
  let b := put d
  let t := Samples.tail ft f
  ⟨d,b,expand hx b.length,f,t,expand ft t.length⟩

def test (name : String) (ps : List Piece) : IO Unit := do
  let plan := (Joint.plan ps).map Trade.Site.cost
  let mut good := 0
  let mut tried := 0
  let mut valid := #[]
  for i in [:ps.length+1] do
    let g := Batch.gap ps i
    let some chosenDir := g.pick | continue
    for a in (canonical g chosenDir)::variants g do
      tried := tried+1
      let wire := a.bytes g {}
      unless inspect {} wire == some (a.record g {}) do continue
      let price := a.measure .stream g {}
      unless plan.any (fun c => decide (Trade.Covers c price)) do
        throw <| IO.userError "uncovered"
      good := good+1
      valid := valid.push price
  let survive := valid.filter fun x => !(valid.any fun y => decide (Trade.Beats y x))
  unless (survive.all fun x => plan.contains x) && (plan.all fun x => survive.contains x) do
    throw <| IO.userError "frontier"
  IO.println s!"{name},{ps.length+1},{tried},{good},{survive.size},{plan.length},{plan.eraseDups.length}"

end MFrontStudy

def main : IO Unit := do
  IO.println "source,gaps,attempts,admitted,efficient_attempts,plan_rows,distinct_costs"
  MFrontStudy.test "empty" []
  MFrontStudy.test "three" Joint.Examples.triple
  MFrontStudy.test "width" [Store.piece (List.replicate 119 65),Store.piece [],Store.piece []]
  MFrontStudy.test "echo" [metadata .metadata [],Store.piece [1],metadata (.repeated false) []]
  MFrontStudy.test "padding" [.padding 122,Store.piece [],.padding 128,Store.piece []]
