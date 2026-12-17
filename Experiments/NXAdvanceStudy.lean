import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.JumpControl

namespace Experiments.NXAdvanceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,policies,initialStops,queries,skippedIssues,maxIssues"
  for w in [0:12] do
    let all := schedules w
    let mut positions := 0
    let mut checks := 0
    let mut saved := 0
    let mut peak := 0
    for xs in all do
      let mut c := Buffer.init xs
      for n in [0:w+1] do
        let mut reference := c
        for goal in [n:w+4] do
          let fast := route c goal
          unless fast == reference && fast.bill == atDemand (min w goal) xs do
            throw <| IO.userError "jump"
          let count := c.pending.length-fast.pending.length
          peak := max peak count
          saved := saved+(count-1)
          reference := request reference (min goal w)
          checks := checks+1
        c := request c n
        positions := positions+1
    IO.println s!"{w},{all.length},{positions},{checks},{saved},{peak}"

end Experiments.NXAdvanceStudy
