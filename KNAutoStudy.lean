import RCompress.Formats.Deflate.Coupled.WindowEncoder

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "span,blocks,accepted,bytes,decoded"
  for d in [0,1,2,7,10,13,14,15,16,31,63,127,240,241,254,255] do
    let mut accepted := 0
    let mut size := 0
    for lo in [:256-d] do
      let xs := (List.range 32).map (fun i => UInt8.ofNat (lo+((17*i)%(d+1)))) ++
        [UInt8.ofNat (lo+d),UInt8.ofNat lo]
      let v := compress xs
      unless v.isSome == decide (d < 15) do throw <| IO.userError "fit"
      if let some out := v then
        unless strict .two xs.length out.toList == some xs do throw <| IO.userError "output"
        accepted := accepted+1
        size := size+out.size
    IO.println s!"{d},{256-d},{accepted},{size},{accepted}"
