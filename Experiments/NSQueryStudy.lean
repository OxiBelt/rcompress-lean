import RCompress.Algorithms.Reservation.ThresholdBudget

namespace Experiments.NSQueryStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "ceiling,depth,allowances,previousPower,fullTree,minimumDepth,queries,largestWork"
  for v in [0,1,2,3,7,8,9,15,16,17,127,128,255,256,32767,32768,32769,2^23,2^24-16,2^62-16,2^64] do
    let k := height v
    let bound := 2*v-1
    let mut checks := 0
    let mut high := 0
    for i in [0,1,v/3,v/2,v-2,v-1] do
      let cutoff := min (v-1) i
      let r := bisect (fun j => (decide (cutoff ≤ j),min bound (2*j+1))) 0 (v-1) k
      unless r.gap == cutoff && r.calls ≤ k && r.probes ≤ r.calls*bound do
        throw <| IO.userError "meter"
      checks := checks+1
      high := max high r.probes
    let minimal := decide (v-1 < 2^k ∧ (k = 0 ∨ 2^(k-1) ≤ v-1))
    unless minimal do throw <| IO.userError "fuel"
    IO.println s!"{v},{k},{v-1+1},{2^(k-1)},{2^k},{minimal},{checks},{high}"

end Experiments.NSQueryStudy
