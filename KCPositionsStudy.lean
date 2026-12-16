import RCompress.Formats.Deflate.Coupled.ShortPositions

open RCompress Deflate Deflate.Coupled
def main : IO Unit := do
  let catalogue := (List.finRange 24).map Catalogue.byte
  let mut listed := 0
  IO.println "index,optimal92,certificate"
  for n in [:256] do
    let u := UInt8.ofNat n
    let possible := decide (shortIndex n)
    let hit := catalogue.contains u
    unless possible == hit && catalogue.count u ≤ 1 do throw <| IO.userError "classification"
    if hit then listed := listed+1
    IO.println s!"{n},{possible},{if hit then toString (catalogue.idxOf u) else "-"}"
  unless listed == 24 do throw <| IO.userError "cardinality"
