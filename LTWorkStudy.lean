import RCompress.Formats.Brotli.Scalars.ScanCost

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,all,pos,fields,pairs,suffix,valid"
  for n in [1,2,4,8,16,31,32,48,64] do
    let xs := (List.range n).map fun i => UInt8.ofNat (65+i%32)
    for all in [true,false] do
      for i in [:n+1] do
        let expected := wire all 37 xs
        let ys := expected.set i 255
        let cost := Mask.cost all .any xs ys
        let actual := Mask.scan all .any xs ys
        unless cost.pairs+cost.suffix ≤ n && cost.pairs == (if all then min n (i+1) else 1)
            && (actual != .reject) == (i == n) do throw <| IO.userError "cost"
        IO.println s!"{n},{all},{i},{(groups xs).length},{cost.pairs},{cost.suffix},{actual != .reject}"
