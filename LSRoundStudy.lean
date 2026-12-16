import RCompress.Formats.Brotli.Scalars.ShiftAction

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,comparisons,changedFirst,changedAll,sameModes"
  for n in [:32] do
    let mut first := 0
    let mut all := 0
    let mut same := 0
    for k in [:256] do
      let xs := (List.range n).map fun j => UInt8.ofNat (k+13*j*j+17*j)
      for p in ([0,1,127,2047,32767,32768,65535] : List Parameter) do
        let a := applyShift false (displacement p) xs
        let b := applyShift true (displacement p) xs
        unless a == applyUnits (.shift p.val) false xs && b == applyUnits (.shift p.val) true xs &&
            a.length == xs.length && b.length == xs.length do throw <| IO.userError "refinement"
        if a != xs then first := first+1
        if b != xs then all := all+1
        if a == b then same := same+1
    IO.println s!"{n},3584,{first},{all},{same}"
