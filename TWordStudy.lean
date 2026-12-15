import RCompress.Formats.Container.TileWords

open RCompress RCompress.Container RCompress.Container.Tiles

def main : IO Unit := do
  IO.println "suffix_bytes,prefix_bytes,inputs,wire_images,directories,hidden_cases"
  for n in [0:21] do
    let mut inputs := 0
    let mut hidden := 0
    let mut records : Std.HashSet Bytes := {}
    let mut keys : Std.HashSet (List (Nat × Bytes)) := {}
    for xs in words n do
      let raw := initial .main xs
      let some f := Frame.parse raw | throw <| IO.userError "syntax"
      let rows := (expected f.entries).entries
      unless span xs == n && raw.length == 9+n && declared f.entries == 0 &&
          rows == ⟨5,copy false⟩ :: entries 9 xs && rows.length ≤ 1+n/4 do
        throw <| IO.userError "layout"
      if xs.contains (some true) then hidden := hidden+1
      inputs := inputs+1
      records := records.insert raw
      keys := keys.insert (rows.map (fun e => (e.ptr,e.head)))
    unless inputs == records.size && inputs == keys.size do throw <| IO.userError "ambiguity"
    IO.println s!"{n},{9+n},{inputs},{records.size},{keys.size},{hidden}"
