import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.FirstHit

namespace Experiments.NNScanStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "size,held,peak,writes,starts,hits,misses,probes,blindProbes"
  for v in [0,1,2,3,7,13,31,64,257,1023] do
    let t : Table := (Array.range v).map fun j => ⟨j*2,j/2⟩
    for (h,b,r) in [(1,2,5),(2,3,4),(3,5,2),(5,6,6)] do
      let p := fixed h b r
      let mut hits := 0
      let mut cost := 0
      for i in [0:v+1] do
        let a := seek p t i 0 (v-i)
        let answer := (List.range' i (v-i)).find? (Plan.test p t)
        unless a.index == answer.getD v && a.cost == (answer.map (fun j => (row t j).spent)).getD 0 &&
            a.probes == a.index-i+(if answer.isSome then 1 else 0) do
          throw <| IO.userError "scan"
        if answer.isSome then hits := hits+1
        cost := cost+a.probes
      IO.println s!"{v},{h},{b},{r},{v+1},{hits},{v+1-hits},{cost},{v*(v+1)/2}"

end Experiments.NNScanStudy
