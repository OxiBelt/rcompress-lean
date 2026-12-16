import RCompress.Formats.Zstd.Templates.Schedule.StreamBuilder

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "request,clipped,input,blocks,emitted,upperBound,edits"
  for n in [0,1,2,7,31,38,39,89,1024,131072,131073,1000000] do
    for bytes in [0,1,2,76,77,351,1025] do
      let xs := (List.range bytes).map (fun i => UInt8.ofNat (128*(i/41%2)+i%16))
      let rows := pieces n xs
      let wire := Schedule.encode n xs
      let joined := wire ++ Schedule.encode 1 [42]
      let decoded := readSeriesFast (Group.profile .rfc) (bytes+1) joined
      let bound := 6+bytes+3*rows.length
      let writes := touches (jobs rows)
      unless rows.flatten == xs && rows.length == Group.turns xs (Group.width n)+1 &&
          decoded == some (xs++[42]) && wire.length ≤ bound && writes ≤ rows.length*16 do
        throw <| IO.userError "partition"
      IO.println s!"{n},{Group.width n},{bytes},{rows.length},{wire.length},{bound},{writes}"
