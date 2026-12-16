import RCompress.Formats.Brotli.Scalars.CanonicalImage

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  let sources : List Bytes := [[],[128,255],[65,66,67,68],[192,0,65],[192,0,225,99,22],
    [227,16,255,243,11,72,33],[247,1,2,3],[65,240,65,0,128],[240,65,77]]
  IO.println "source,all,period,phase,normalized,distinct,duplicates"
  for (xs,i) in sources.zipIdx do
    for every in [false,true] do
      let key := normal every xs
      let period := Scalars.period every xs
      let nonce := phase every xs
      unless applyShift every nonce key == xs && phase every key == 0 do
        throw <| IO.userError "normal"
      let mut seen := #[]
      for n in [:513] do
        let w := applyShift every n xs
        if !seen.contains w then seen := seen.push w
      unless seen.size == min period 513 do throw <| IO.userError "period"
      let tag := String.intercalate "-" (key.map (fun x => toString x.toNat))
      IO.println s!"{i},{every},{period},{nonce},{tag},{seen.size},{513-seen.size}"
