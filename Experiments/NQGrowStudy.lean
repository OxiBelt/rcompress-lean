import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.GuardedMarks

namespace Experiments.NQGrowStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "target,h,p,r,policies,solved,provedImpossible,noSeed,blockedAppend,blockedReplay"
  for v in [0,1,2,31,127,511,2048,32768] do
    for (h,b,r) in [(1,2,13),(2,3,3),(2,3,4),(3,4,4),(7,9,9)] do
      let p := fixed h b r
      let mut solved := 0
      let mut infeasible := 0
      let mut start := 0
      let mut stopped := 0
      let mut back := 0
      for words in [0,1,2,8,128,1024] do
        for reads in [0,1,63,511,4096,65536,131072] do
          let q : Resources := ⟨words,reads⟩
          match attempt p q v with
          | .ok res =>
            unless decide (Allows q (observed res)) do throw <| IO.userError "limit"
            match res with
            | .ok _ => solved := solved+1
            | .error _ => infeasible := infeasible+1
          | .error e =>
            unless decide (Allows q e.used) && !(decide (Allows q e.missing)) do
              throw <| IO.userError "early"
            if e.rows == 0 then start := start+1
            else if e.rows == v+1 then back := back+1
            else stopped := stopped+1
      IO.println s!"{v},{h},{b},{r},42,{solved},{infeasible},{start},{stopped},{back}"

end Experiments.NQGrowStudy
