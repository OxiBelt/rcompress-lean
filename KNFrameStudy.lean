import RCompress.Formats.Deflate.Coupled.NibbleBlock

open RCompress Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,input,limit,suffix,stream_ok,file_ok"
  for a in ([0,1,2,3,48,116,241] : List Window) do
    for n in [0,1,2,13,16,27] do
      let xs := (List.range n).map (fun i => restore a (i%15))
      for k in [n-1,n,n+1] do
        for rest in [[],[255],[3,4,5,6]] do
          let bytes := Deflate.Coupled.Nibble.encode a xs ++ rest
          let s := readStream .complete 32768 [] k bytes
          let f := inflate k bytes
          unless s == result k xs rest && f == (if n ≤ k ∧ rest = [] then some xs else none) do
            throw <| IO.userError "suffix"
          IO.println s!"{a.val},{n},{k},{rest.length},{s.isSome},{f.isSome}"
