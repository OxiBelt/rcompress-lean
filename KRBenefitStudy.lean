import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitBenefits

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "length,state,positive,realized,freeSwitch,largest"
  for n in [:7] do
    let js := jobs (Nested.source.take n)
    for s in [none,some 0,some 238,some 239] do
      let f := (Schedule.loop (backward s js)).view
      let mut positive := 0
      let mut freeCount := 0
      let mut peak := 0
      for t in none::(List.finRange 241).map some do
        let v := benefit s js t
        unless v ≤ credit t && terminal s js t+v == value s js+credit t &&
            v == (f.best t).saved-f.common.saved do throw <| IO.userError "price"
        peak := max peak v
        if v > 0 then
          positive := positive+1
          let ms := witness s js t
          unless exitState s ms == t do throw <| IO.userError "exit"
          if v == credit t then freeCount := freeCount+1
      IO.println s!"{n},{(s.map Fin.val).getD 241},{positive},{positive},{freeCount},{peak}"
