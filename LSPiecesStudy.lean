import RCompress.Formats.Brotli.Scalars.WordRelation

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "head,second,first0,first1,all0,all1,match"
  for i in [:256] do
    for j in [0,65,127,192,255] do
      let xs : Bytes := [UInt8.ofNat i,UInt8.ofNat j]
      let a := applyShift false 1 xs
      let b := applyShift true 1 xs
      unless a == applyUnits (.shift 1) false xs && b == applyUnits (.shift 1) true xs &&
          ((a != b) == (need (UInt8.ofNat i) == 1 && decide (j < 128))) do
        throw <| IO.userError "first"
      IO.println s!"{i},{j},{a[0]!},{a[1]!},{b[0]!},{b[1]!},{a == b}"
