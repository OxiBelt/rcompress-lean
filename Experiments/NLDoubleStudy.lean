import RCompress.Algorithms.Reservation.Twice

namespace Experiments.NLDoubleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "ceiling,events,writes,peak,examined,maxSeenWrites,maxSeenDemand"
  for v in [1,2,3,4,7,8,9,16,17,64,256,4096,32768,8388608,2^24-16,2^62-16] do
    let plan := doubling v
    let demands := if v ≤ 32768 then List.range' 1 v
      else (plan.flatMap (fun i => [i,i+1])).filter (· ≤ v)
    let mut peak := 0
    let mut num := 0
    let mut den := 1
    for n in demands do
      let b := atDemand n plan
      unless b.held ≤ 2*n && b.peak ≤ 3*n && b.writes ≤ 4*n do throw <| IO.userError "double"
      peak := max peak b.peak
      if b.writes*den > num*n then
        num := b.writes
        den := n
    unless top plan == v && plan.length ≤ v.log2+2 do throw <| IO.userError "event count"
    IO.println s!"{v},{plan.length},{plan.sum},{peak},{demands.length},{num},{den}"

end Experiments.NLDoubleStudy
