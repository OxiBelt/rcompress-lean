import RCompress.Formats.Zstd.Templates.Schedule.BlockRealization

open RCompress Zstd Huffman Templates Templates.Schedule

def main : IO Unit := do
  IO.println "start,bytes,old,kind,header,emitted"
  for a in ([0,3,14,121,240] : List Pairs.Origin) do
    for n in [0,1,7,10,38,39,1023,1024,1025] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      for s in [none,some a,some ⟨(a.val+1)%241,by omega⟩] do
        for pick in [none,some a] do
          let b := emit s xs true pick
          let p := (Group.ctx .rfc)
          let output := (Templates.block p (tracks s) [42] n b).map Prod.fst
          unless output == some xs && b.last do throw <| IO.userError "transfer"
          let fresh := if pick.isSome then charge s a else 0
          IO.println s!"{a.val},{n},{(s.map Fin.val).getD 241},{b.kind},{fresh},{b.bytes.length}"
