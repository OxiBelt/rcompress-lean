import RCompress.Formats.Zstd.Templates.ByteGate

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "origin,items,streams,bytes,valid,truncated,bad_marker"
  for a in ([0,48,117,240] : List Pairs.Origin) do
    for n in [6,7,8,9,10,11,12,13,31,127,1023,1024] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      for four in [false,true] do
        let data := if four then Pairs.parallelWire a xs else Pairs.forward a xs
        let h : Literals.Header := ⟨3,n,data.length,four⟩
        let run := Templates.guarded (Pairs.book a) h
        let ok := run data.toArray
        let short := run data.dropLast.toArray
        let wrong := run (data.dropLast++[0]).toArray
        unless ok == some xs && short.isNone && wrong.isNone do
          throw <| IO.userError "guard"
        IO.println s!"{a.val},{n},{if four then 4 else 1},{data.length},{ok.isSome},{short.isSome},{wrong.isSome}"
