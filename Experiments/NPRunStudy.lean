import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkedBuild

namespace Experiments.NPRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "unit,targets,completed,blocked,wordCount,maxWords,bitReads,probes"
  for d in [1,2,3,4,8,16] do
    if pos : 0 < d then
      let mut total := 0
      let mut failed := 0
      let mut words := 0
      let mut largest := 0
      let mut cost := 0
      let mut probes := 0
      for h in [d-1,d,d+1,2*d,3*d,8*d] do
        for a in [2*d-1,2*d,3*d,5*d,10*d] do
          for r in [d,2*d,3*d,4*d,5*d,8*d] do
            let p := ratio h a r d pos
            for v in [0,1,7,31,64,127,511,4096] do
              total := total+1
              match Plan.build p v, buildPacked p v with
              | .ok s,.ok m =>
                unless s.probes == m.probes && s.cursor == m.cursor &&
                    Marks.last s.rows == m.high && s.rows.size == m.size &&
                    m.bits.size == m.high/64+1 && m.reads == fee s.rows s.cursor do
                  throw <| IO.userError "valid"
                cost := cost+m.reads
                words := words+m.bits.size
                largest := max largest m.bits.size
                probes := probes+m.probes
              | .error e,.error f =>
                let .ok a := Plan.build p (e.atSize-1) | throw <| IO.userError "obstruction"
                unless e == f.stop && f.reads == Marks.last a.rows && f.words == f.reads/64+1 do
                  throw <| IO.userError "failure"
                failed := failed+1
                cost := cost+f.reads
                words := words+f.words
                largest := max largest f.words
                probes := probes+e.probes
              | _,_ => throw <| IO.userError "status"
      IO.println s!"{d},{total},{total-failed},{failed},{words},{largest},{cost},{probes}"

end Experiments.NPRunStudy
