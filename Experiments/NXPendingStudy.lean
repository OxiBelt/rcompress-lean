import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.PendingHistory

namespace Experiments.NXPendingStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "window,plans,reachable,continuations,checks,stableThrough,atLimit"
  for w in [0:13] do
    let plans := schedules w
    let mut samples := 0
    let mut more := 0
    let mut equal := 0
    let mut last := 0
    for plan in plans do
      let mut c := Buffer.init plan
      for i in [0:w+1] do
        let expected := (plan.filter (fun n => n > (atDemand i plan).held)).reverse
        unless c.pending == expected && c.bill == atDemand i plan do throw <| IO.userError "pending"
        if c.pending.isEmpty then last := last+1
        samples := samples+1
        more := more+c.pending.length
        for j in [i:c.bill.held+1] do
          unless c.bill == atDemand j plan do throw <| IO.userError "advance"
          equal := equal+1
        c := request c i
    IO.println s!"{w},{plans.length},{samples},{more},{samples+equal},{equal},{last}"

end Experiments.NXPendingStudy
