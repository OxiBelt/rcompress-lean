import RCompress.Formats.Container.TileCodec

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,extent,trials,ranks,noncanonical,changed_visibility,wrong_directory"
  for c in [Convention.main,.ordering] do
    let p : Policy := {profile := {convention := c}}
    for n in List.range 14 ++ [16,20,32,64,103,104,128,256,512] do
      let k := (roll base n).here
      let cases := min 96 k
      let mut accepted := 0
      let mut changed := 0
      let mut mismatched := 0
      let mut rejected := 0
      for j in [0:cases] do
        let id := (k-1)*j/(cases-1)
        let some ts := Snapshot.load n id | throw <| IO.userError "rank"
        let xs := initial c ts
        let some r := Codec.encode c xs | throw <| IO.userError "encoding"
        let tail := Trailing.appendix (source ts)
        unless r.id == id && r.extent == n && Codec.decode c r == some xs &&
            r.id < 2^(Density.fast n) && Codec.decideTail p std r tail do
          throw <| IO.userError "restore"
        accepted := accepted+1
        let nz := xs++[128,0]
        unless (Frame.parse nz).isSome && (Codec.encode c nz).isNone do
          throw <| IO.userError "noncanonical"
        rejected := rejected+1
        let others := ts.map fun t => t.map (!·)
        unless Codec.decideTail p std r (Trailing.appendix (source others)) == (ts == others) do
          throw <| IO.userError "layout"
        if ts != others then changed := changed+1
        let some ys := Snapshot.load n ((id+1)%k) | throw <| IO.userError "next"
        let close := Trailing.appendix (source ys)
        unless Codec.decideTail p std r close == Gaps.Accept p std xs close &&
            Gaps.Accept p std xs close == (k == 1) do throw <| IO.userError "continuation"
        if k > 1 then mismatched := mismatched+1
      unless (Codec.decode c ⟨n,k⟩).isNone do throw <| IO.userError "first invalid"
      IO.println s!"{c == .ordering},{n},{cases},{accepted},{rejected},{changed},{mismatched}"
