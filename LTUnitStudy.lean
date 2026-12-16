import RCompress.Formats.Brotli.Scalars.FieldConstraint

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "bytes,pairs,feasible,mismatch,parameterChecks"
  for n in [:5] do
    let mut live := 0
    let mut total := 0
    for i in [:256] do
      let xs := (List.range n).map (fun j => UInt8.ofNat (i+j*53))
      let y := move 1 xs
      let z := move 32768 xs
      for ys in [xs,y,z,xs.reverse,xs.dropLast,xs.set 1 255,xs++[128]] do
        let c := Mask.check xs ys
        if c != .reject then
          live := live+1
          unless move (displacement c.first) xs == ys do throw <| IO.userError "first"
        for p in ([0,1,63,127,128,2047,2048,32767,32768,65535] : List Parameter) do
          unless decide (c.Allows p) == (move (displacement p) xs == ys) do
            throw <| IO.userError "match"
        total := total+1
    IO.println s!"{n},{total},{live},{total-live},{total*10}"
