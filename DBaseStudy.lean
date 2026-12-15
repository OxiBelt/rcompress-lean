import RCompress.Formats.Container.PositiveThreshold

open RCompress RCompress.Container RCompress.Container.Placement
open RCompress.Container.Placement.Batch RCompress.Container.Placement.Batch.Trials

def main : IO Unit := do
  IO.println "rows,spacing,full_events,growth_events,queries,last_span,first_span"
  for n in [0,1,2,8,16,31,64,128,256] do
    for gap in [4,127,128,16384,2^27,2^44] do
      let es := exampleRows n gap
      let got := scores es
      let mut last := 0
      for i in [0:n+1] do
        let t := atIndex es i
        let some now := got[i]? | throw <| IO.userError "length"
        unless addresses (sources es) i == moving t && solve t == now && now ≥ last do
          throw <| IO.userError "release or value"
        last := now
      let count := (marks (sources es)).length
      IO.println s!"{n},{gap},{8*n},{count},{got.length},{got.headD 0},{last}"
