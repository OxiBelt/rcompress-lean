import RCompress.Formats.Deflate.Coupled.NibbleStore

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,plain,header,payload,total,decoded"
  for a in ([0,1,2,4,20,48,118,139,201,241] : List Window) do
    for n in [0,1,7,16,31,256,257,258,259,4096,65535,65536] do
      let xs := (List.range n).map (fun i => restore a ((i+5*(i/7))%15))
      let compressed := store a xs
      unless compressed.size == (tier a).bytes+n/2+1 &&
          strict .two n compressed.toList == some xs &&
          (n == 0 || (strict .biased (n-1) compressed.toList).isNone) do
        throw <| IO.userError "array"
      IO.println s!"{a.val},{n},{(tier a).bytes},{n/2+1},{compressed.size},true"
