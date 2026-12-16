import RCompress.Formats.Brotli.Scalars.FieldInverse

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,cases,active,retained"
  for n in [:7] do
    let mut active := 0
    for x in [:256] do
      for y in [:256] do
        let data : Bytes := [UInt8.ofNat x,UInt8.ofNat y,UInt8.ofNat (x+y),UInt8.ofNat (3*y),66,255]
        let part := data.take n
        let s := image part
        unless restore s == part do throw <| IO.userError "inverse"
        if s.shape.modulus > 1 then active := active+1
    IO.println s!"{n},65536,{active},{65536-active}"
