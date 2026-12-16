import RCompress.Formats.Brotli.Scalars.LargestModulus

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,all,trials,one,seven,eleven,sixteen,twentyOne"
  for n in [:32] do
    for every in [false,true] do
      let sizes := [1,128,2048,65536,2097152]
      let mut counts := Array.replicate 5 0
      for i in [:512] do
        let xs := (List.range n).map (fun j => UInt8.ofNat (i*37+j*j+51*j+i*j))
        let p := period every xs
        let q := phase every xs
        let ps := focus every (groups xs)
        let d := 13*i+65537
        let ys := applyShift every d xs
        unless p == (ps.map modulus).foldl max 1 && period every ys == p &&
            phase every ys == (q+d)%p && ps.all (fun y => p%modulus y == 0) do
          throw <| IO.userError "pivot"
        let slot := sizes.idxOf p
        counts := counts.modify slot (·+1)
      IO.println s!"{n},{every},512,{counts[0]!},{counts[1]!},{counts[2]!},{counts[3]!},{counts[4]!}"
