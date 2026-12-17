import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.SnapshotDeltas

namespace Experiments.MGChangeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "pattern,requests,limits,nonzeroFrequency,slots,hits,misses"
  for step in [1,2,3,17,31,137,2048,4097] do
    let qs := (List.range 300).map fun i => ((7*i)%35,(i*step)%2051)
    let mut a := price w 0 qs
    let mut drops := 0
    for i in [:2050] do
      let add := columns w i
      let saved := frequency w qs i
      let next := tick a add saved
      unless next == price w (i+1) qs && (saved > add) == (next.work < a.work) do
        throw <| IO.userError "delta"
      if saved > 0 then drops := drops+1
      a := next
    IO.println s!"{step},{qs.length},2050,{drops},{a.slots},{a.hits},{a.misses}"

end Experiments.MGChangeStudy
