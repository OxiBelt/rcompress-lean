import RCompress.Algorithms.Reservation.ThresholdSearch

namespace Experiments.NSBinaryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "span,fuel,queries,totalCalls,leastCalls,mostCalls,probeCharges"
  for width in [0,1,2,3,4,7,8,9,15,16,17,31,32,127,255,256,511,1023,32767,32768] do
    let k := if width == 0 then 0 else width.log2+1
    let mut few := k
    let mut many := 0
    let mut calls := 0
    let mut probes := 0
    let lo := 19
    for threshold in [lo:lo+width+1] do
      let report := bisect (fun j => (decide (threshold ≤ j),j%7+1)) lo width k
      unless report.gap == threshold && report.calls ≤ k && report.probes ≤ 7*report.calls do
        throw <| IO.userError "bisect"
      few := min few report.calls
      many := max many report.calls
      calls := calls+report.calls
      probes := probes+report.probes
    IO.println s!"{width},{k},{width+1},{calls},{few},{many},{probes}"

end Experiments.NSBinaryStudy
