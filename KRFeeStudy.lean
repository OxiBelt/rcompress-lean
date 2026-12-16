import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors
import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.TransferPrice

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "state,credit,exits,asymmetric,maximum,debitViolation"
  let states := none :: (List.finRange 241).map some
  let js := jobs (Nested.source ++ [spike 240,spike 15,spike 240])
  let f := (Schedule.loop js).view
  for s in states do
    let mut asym := 0
    let mut peak := 0
    for t in states do
      unless due s t+credit s == due t s+credit t &&
          price f s js ≤ price f t js+due s t do throw <| IO.userError "value"
      if due s t != due t s then asym := asym+1
      peak := max peak (due s t)
    IO.println s!"{(s.map Fin.val).getD 241},{credit s},{states.length},{asym},{peak},0"
