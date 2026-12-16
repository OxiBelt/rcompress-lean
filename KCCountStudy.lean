import RCompress.Formats.Deflate.Coupled.HeightBands

open RCompress Deflate.Dynamic Deflate.Dynamic.Floor Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "field_count,height_bound,first_available,leaves,command_floor,ceiling,possible"
  for h in [4:20] do
    let t := 10-h/2
    let first := ((permutation.take h).filter (fun w => decide (0 < w ∧ w < 16))).min?.getD 16
    let bill := if h < 8 then 64 else if h < 18 then minimumCharge t else 19
    let ceiling := 96-(17+3*h+2*t)
    unless first ≥ t && (bill > ceiling || h ≥ 12) do throw <| IO.userError "bounds"
    IO.println s!"{h},{t},{first},{2^t},{bill},{ceiling},{decide (bill ≤ ceiling)}"
