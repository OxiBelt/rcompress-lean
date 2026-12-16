import RCompress.Formats.Deflate.Coupled.MinimumMenu

open RCompress Deflate Deflate.Coupled.Band

def main : IO Unit := do
  let index := List.range 256
  let mut histogram := Array.replicate 7 0
  let masks := index.map (fun i => menu.map (fun b => canUse b i))
  IO.println "mask,entries,covered,upper"
  for m in [:64] do
    let chosen := (List.range 6).filter (m.testBit ·)
    let v := masks.countP (fun row => chosen.any (fun i => row[i]?.getD false))
    let bound := min 80 (15*chosen.length)
    unless v ≤ bound && ((v == 80) == (m == 63)) do throw <| IO.userError "coverage"
    histogram := histogram.modify chosen.length (fun u => max u v)
    IO.println s!"{m},{chosen.length},{v},{bound}"
  unless histogram == #[0,15,30,45,60,75,80] do throw <| IO.userError "maxima"
