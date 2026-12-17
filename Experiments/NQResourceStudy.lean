import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.DistinctFailure

namespace Experiments.NQResourceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "target,h,p,r,profiles,scans,appends,permittedWalks,bitProbes"
  for v in [0,1,3,7,15,63,127,511,1024] do
    for (h,b,r) in [(1,2,v+1),(2,3,3),(2,3,4),(4,6,4)] do
      let p := fixed h b r
      let mut scans := 0
      let mut appends := 0
      let mut walks := 0
      let mut cost := 0
      for w in [1,2,3,8,64,256] do
        for bits in [0,1,2,31,64,127,2048,4096] do
          let q : Resources := ⟨w,bits⟩
          let mut m := seedState
          for _ in [0:v] do
            let (ans,total) := Marks.inspect p m
            unless m.bits.size ≤ w && m.reads ≤ total && total ≤ bits &&
                ans.probes ≤ 2*m.size-1 do throw <| IO.userError "live"
            scans := scans+1
            cost := cost+total-m.reads
            if ans.index ≥ m.size || !(decide (Allows q (nextUse m ans))) then break
            m := Marks.update m ans total
            appends := appends+1
            unless decide (Allows q (installed m)) do throw <| IO.userError "step"
          if m.size == v+1 && decide (Allows q (required (.ok m))) then
            unless decide (Allows q (observed (.ok m))) do throw <| IO.userError "finish"
            walks := walks+1
      IO.println s!"{v},{h},{b},{r},48,{scans},{appends},{walks},{cost}"

end Experiments.NQResourceStudy
