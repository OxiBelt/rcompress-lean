import RCompress.Formats.Deflate.Coupled.NibblePrefix

open RCompress Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,letters,unused_high,preserved,strict,reencode_same"
  for a in ([0,2,42,96,122,210,241] : List Window) do
    for n in [0,2,14] do
      let xs := (List.range n).map (fun i => restore a (i%15))
      let v := Deflate.Coupled.Nibble.encode a xs
      for q in [:16] do
        let alt := v.dropLast ++ [fuse 15 q]
        let rest := [42,43,44]
        unless readStream .complete 32768 [] n (alt++rest) == some (xs,rest) &&
            inflate n alt == some xs && ((alt == v) == (q == 0)) do
          throw <| IO.userError "padding"
        IO.println s!"{a.val},{n},{q},true,true,{alt == v}"
