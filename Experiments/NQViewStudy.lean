import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.MarkDecision

namespace Experiments.NQViewStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "held,peak,rate,targets,completed,infeasible,resourceWithPlan,resourceWithoutPlan,zero"
  for (h,b,r) in [(0,0,0),(1,2,3),(1,2,8),(2,3,3),(2,3,4),(3,4,4),(8,9,8)] do
    let p := fixed h b r
    let mut n := 0
    let mut solved := 0
    let mut empty := 0
    let mut failed := 0
    let mut low := 0
    let mut lack := 0
    for v in [0:13] do
      let correct := oracle p v
      for w in [0,1,2,4] do
        for r in [0,1,3,7,15,63,256] do
          n := n+1
          let q := Resources.mk w r
          match decidePlan p q v with
          | .error _ =>
            unless !(decide (Capped.Fits p q v)) do throw <| IO.userError "denial"
            if correct.isSome then low := low+1 else lack := lack+1
          | .ok x =>
            unless decide (Capped.Fits p q v) && x == correct do throw <| IO.userError "answer"
            if x.isSome then solved := solved+1 else failed := failed+1
            if x == some [] then empty := empty+1
    IO.println s!"{h},{b},{r},{n},{solved},{failed},{low},{lack},{empty}"

end Experiments.NQViewStudy
