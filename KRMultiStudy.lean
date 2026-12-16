import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.SequentialRisk

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "horizon,batches,budget,bytes,risk,exit,committed"
  let xs := ((List.replicate 4 (Nested.source ++ [costly,spike 240,spike 48])).flatten)
  for h in [1,2,3,4,5,7,12,18,36,72] do
    let ps := divide h xs
    for b in [0,1,2,4,6] do
      let mut state : State := none
      let mut raw : Bytes := []
      let mut risk := 0
      for (p,i) in ps.zipIdx do
        let q := send state p b (i+1 == ps.length)
        raw := raw++Group.body q.emitted
        risk := risk+q.risk
        state := q.state
      let answer := Robust.stream b none ps
      let wire := wrap answer.emitted
      unless answer.cost == raw.length && Group.body answer.emitted == raw &&
          answer.state == state && answer.risk == risk &&
          readSeriesFast (Group.profile .rfc) xs.flatten.length wire == some xs.flatten do
        throw <| IO.userError "chain"
      IO.println s!"{h},{ps.length},{b},{wire.length},{risk},{(state.map Fin.val).getD 241},{answer.emitted.length}"
