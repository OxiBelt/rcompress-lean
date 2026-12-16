import RCompress.Formats.Brotli.Scalars.StablePartition

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "bytes,words,firstChanged,allChanged,boundaryChanges"
  for n in [:32] do
    let mut first := 0
    let mut all := 0
    for x in [:256] do
      let xs := (List.range n).map fun j => UInt8.ofNat (x+73*j+23*j*j)
      let ps := groups xs
      for v in [1,32768,2064384,2097151] do
        for mode in [false,true] do
          let ys := applyShift mode v xs
          unless groups ys == act mode v ps && (groups ys).map List.length == ps.map List.length do
            throw <| IO.userError "boundaries"
          if xs != ys then
            if mode then all := all+1 else first := first+1
    IO.println s!"{n},256,{first},{all},0"
