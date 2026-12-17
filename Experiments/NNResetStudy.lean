import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RestartProbes

namespace Experiments.NNResetStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "target,held,peak,rate,status,probes,restartProbes,skipSum"
  for v in [0,1,2,31,128,511,1024,2048] do
    for (h,b,r) in [(2,3,4),(1,2,v+1),(1,2,7),(2,4,3),(6,7,8),(6,7,4)] do
      let p := fixed h b r
      let mut t := root
      let mut paid := 0
      let mut diff := 0
      let mut total := 0
      let mut success := true
      for _ in [0:v] do
        let a := scan p t
        let b := restart p t
        unless a.index == b.index && a.cost == b.cost && a.probes+t.cursor == b.probes+t.probes do
          throw <| IO.userError "forward scan"
        paid := paid+b.probes
        diff := diff+t.cursor
        total := a.probes
        if a.index == t.rows.size then
          success := false
          break
        t := record t a
      unless total+diff == paid do throw <| IO.userError "saving"
      IO.println s!"{v},{h},{b},{r},{success},{total},{paid},{diff}"

end Experiments.NNResetStudy
