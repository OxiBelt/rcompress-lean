import RCompress.Formats.Brotli.Segmentation.BothSaturated

namespace Experiments.MCCycleStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "length,reduced,reachable,cumulative,differsFromPrevious"
  let mut now := Joint.front 0
  let mut union := 0
  let mut series := #[]
  for n in [:146] do
    let k := if n < 25 then n else 25+(n-25)%12
    if n ≤ 37 then series := series.push now
    union := union ||| now
    let count := Joint.pop 13 now
    let seen := Joint.pop 13 union
    let change := if n == 0 then false else
      series[if n ≤ 25 then n-1 else 25+(n-26)%12]? != some now
    unless series[k]? == some now && (n < 25 || count == 4997) &&
        (n < 18 || seen == 5256) do throw <| IO.userError "cycle"
    if n < 40 || n%12 == 1 then IO.println s!"{n},{k},{count},{seen},{change}"
    now := Joint.iterate now

end Experiments.MCCycleStudy
