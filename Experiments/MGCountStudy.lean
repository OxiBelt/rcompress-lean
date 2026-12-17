import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.SnapshotHistogram

namespace Experiments.MGCountStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,cap,lookups,seen,rejectedOrOutside,maxBucket"
  for n in [0,1,31,256,4096,65536] do
    let qs := (List.range n).map fun i => ((i*31)%33,(i*65537+3)%2100)
    for k in [0,1,32,255,1024,2049] do
      let a := histogram w k qs
      let b := tally w (histogram w k (qs.take (n/3))) (qs.drop (n/3))
      unless a == b && a.size == k do throw <| IO.userError "resumption"
      let mut count := 0
      for i in [:k] do
        if n > 4096 && i%251 != 0 then continue
        unless a[i]? == some (frequency w qs i) do throw <| IO.userError "histogram"
        count := count+1
      let total := a.foldl (·+·) 0
      unless total == (price w k qs).hits do throw <| IO.userError "sum"
      IO.println s!"{n},{k},{count},{total},{n-total},{a.foldl max 0}"

end Experiments.MGCountStudy
