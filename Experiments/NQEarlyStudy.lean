import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.GuardedWork

namespace Experiments.NQEarlyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "v,h,p,r,cases,refused,fullRows,observedProbes,observedReads,maximumWords"
  for v in [0,1,2,3,7,31,64,127,1024,32768] do
    for (h,b,r) in [(1,2,v+1),(1,2,37),(2,3,4),(3,4,4),(7,8,6)] do
      let p := fixed h b r
      let mut n := 0
      let mut refused := 0
      let mut last := 0
      let mut probes := 0
      let mut bits := 0
      let mut peak := 0
      for w in [0,1,2,3,8,64,256,1024] do
        for r in [0,1,7,63,64,1024,4096] do
          let q : Resources := ⟨w,r⟩
          n := n+1
          let .error e := attempt p q v | continue
          unless decide (Allows q e.used ∧ ¬Allows q e.missing ∧ e.rows ≤ v+1 ∧ e.probes ≤ 2*v) do throw <| IO.userError "early"
          refused := refused+1
          if e.rows == v+1 then last := last+1
          probes := probes+e.probes
          bits := bits+e.used.reads
          peak := max peak e.used.words
      IO.println s!"{v},{h},{b},{r},{n},{refused},{last},{probes},{bits},{peak}"

end Experiments.NQEarlyStudy
