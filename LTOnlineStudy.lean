import RCompress.Formats.Brotli.Scalars.OnlineMatching

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,mode,trials,accepted,empty,leastReplays"
  for n in [:32] do
    for every in [false,true] do
      let mut accepted := 0
      let mut trials := 0
      for i in [:128] do
        let xs := (List.range n).map fun j => UInt8.ofNat (i*7+j*j*41+i*j)
        let shifted := wire every 65281 xs
        for ys in [xs,shifted,shifted.reverse,shifted.dropLast,shifted++[0],shifted.set 0 240] do
          let rule := Mask.scan every .any xs ys
          unless rule == Mask.compareGroups every xs ys &&
              (inferShift every xs ys).isNone == (rule == .reject) do
            throw <| IO.userError "stream"
          if rule != .reject then
            unless wire every rule.first xs == ys do throw <| IO.userError "witness"
            accepted := accepted+1
          trials := trials+1
      IO.println s!"{n},{every},{trials},{accepted},{trials-accepted},{accepted}"
