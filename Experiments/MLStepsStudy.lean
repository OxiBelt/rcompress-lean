import RCompress.Formats.Brotli.Snapshots.Pages.CombinedTraffic

namespace Experiments.MLStepsStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "width,entries,separate,merged,saved,largest"
  for w in [:33] do
    let mut a := 0
    let mut b := 0
    let mut peak := 0
    for i in [:4096] do
      let seen := Ends.separateBytes w i
      let after := Ends.mergedBytes w i
      unless seen == after+(if w*i%8 == 0 then 0 else 1) && (w > 15 || after ≤ 5) do
        throw <| IO.userError "overlap"
      a := a+seen
      b := b+after
      peak := max peak after
    IO.println s!"{w},4096,{a},{b},{a-b},{peak}"

end Experiments.MLStepsStudy
