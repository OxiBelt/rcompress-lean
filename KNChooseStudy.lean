import RCompress.Formats.Deflate.Coupled.WindowChoice

open RCompress Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "value,window,bytes,global_dynamic_optimum,regret"
  for i in [:256] do
    let x := UInt8.ofNat i
    let some a := choose [x] | throw <| IO.userError "miss"
    let v := store a [x]
    let opt := Coupled.Band.optimum x
    unless (v.size == 12) == decide (Coupled.Band.Region i) &&
        v.size ≥ opt && v.size ≤ opt+1 && strict .two 1 v.toList == some [x] do
      throw <| IO.userError "compare"
    IO.println s!"{i},{a.val},{v.size},{opt},{v.size-opt}"
