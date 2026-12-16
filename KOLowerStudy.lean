import RCompress.Formats.Zstd.Huffman.Reduction.TableLowerBound

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "method,mask,targets,anchors"
  for (p,i) in menu8.zipIdx do
    let fees := (row p).toArray
    let hits (j : Band) :=
      match fees[(stop j).val]?.getD none with
      | none => false
      | some m => decide (m ≤ expected j)
    let mask := (List.finRange 10).filter hits
    let witness := anchors.filter hits
    unless witness.length == 1 do throw <| IO.userError "anchor"
    let key := String.intercalate "+" (mask.map (fun j => toString (expected j)))
    IO.println s!"{i},{key},{mask.length},{witness.length}"
