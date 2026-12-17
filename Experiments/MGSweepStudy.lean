import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.SnapshotPath

namespace Experiments.MGSweepStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "queries,limit,bins,bills,crossChecks,directRequestTests,histogramMarks,columnTests"
  for n in [0,1,127,4096,65536] do
    let qs := (List.range n).map fun i => ((i*7)%36,(i*54321)%2200)
    for k in [0,1,32,257,2048,4096] do
      let prices := sweep w qs k
      let mut count := 0
      for i in [:k+1] do
        if n > 127 && i%257 != 0 && i != k then continue
        unless prices[i]? == some (price w i qs) do throw <| IO.userError "path"
        count := count+1
      unless prices.size == k+1 do throw <| IO.userError "length"
      IO.println s!"{n},{k},{k},{prices.size},{count},{(k+1)*n},{n},{28*k}"

end Experiments.MGSweepStudy
