import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.BackwardWitness

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "chunks,targets,minimum,maximum,installed,alternateLogs"
  let parts := Nested.source ++ [spike 240,spike 0,spike 1,spike 48]
  let states : List State := [none,some 0,some 1,some 48,some 238,some 239,some 240]
  for n in [1:11] do
    let chunks := parts.take n
    let js := jobs chunks
    let mut hits := 0
    let mut diff := 0
    let mut hi := 0
    for t in states do
      let ms := witness none js t
      let e := exitState none ms
      let raw := wrap (render none ms chunks.length chunks)
      if e == t then hits := hits+1
      if ms != decisionAt none js then diff := diff+1
      unless raw.length+due e t == 6+terminal none js t &&
          readSeriesFast (Group.profile .rfc) chunks.flatten.length raw == some chunks.flatten do
        throw <| IO.userError "replay"
      hi := max hi (raw.length-6)
    IO.println s!"{n},{states.length},{value none js},{hi},{hits},{diff}"
