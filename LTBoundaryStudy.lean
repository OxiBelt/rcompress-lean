import RCompress.Formats.Brotli.Scalars.AlignedSource

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,words,cuts,full,partial,partialMismatch"
  for n in [1,2,3,4,5,7,11,17,24,31] do
    let mut valid := 0
    let mut bad := 0
    for i in [:256] do
      let xs := (List.range n).map fun j => UInt8.ofNat (i+53*j+33*j*j)
      let out := wire true 1 xs
      for k in [:n+1] do
        let x := xs.take k
        let y := xs.drop k
        let aligned := (groups x).all (fun u => u.length == width u)
        let exact := wire true 1 x ++ wire true 1 y == out
        if aligned then
          unless exact do throw <| IO.userError "cut"
          valid := valid+1
        else if !exact then bad := bad+1
    let total := 256*(n+1)
    IO.println s!"{n},256,{total},{valid},{total-valid},{bad}"
