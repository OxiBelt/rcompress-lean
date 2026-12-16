import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.GuaranteedTie

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "width,old,budget,paid,risk,retained,freeFuture"
  for h in [0,1,2,3,7,13,31,63] do
    for s in ([none,some 240] : List State) do
      for b in [0,1,4,6] do
        let js := jobs (Adverse.row h)
        let q := withLimit s js b
        let e := exitState s q.marks
        let future := [[],[spike 240],[spike 0],Nested.source,[costly,midpoint]]
        for xs in future do
          unless q.cost+value e (jobs xs) == value s (js++jobs xs) do
            throw <| IO.userError "future"
        unless q.risk == 0 && e == some 240 do throw <| IO.userError "state"
        IO.println s!"{h+1},{(s.map Fin.val).getD 241},{b},{q.cost},{q.risk},{e.isSome},{future.length}"
