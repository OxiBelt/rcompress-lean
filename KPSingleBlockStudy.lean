import RCompress.Formats.Zstd.Templates.LiteralBlock

open RCompress Zstd Templates Huffman
def main : IO Unit := do
  IO.println "origin,literals,window_mode,frame_bytes,accepted,missing_prior"
  for a in ([0,17,48,97,114,239,240] : List Pairs.Origin) do
    for n in [0,1,6,7,8,9,31,128,1024] do
      let xs := (List.range n).map (fun i => Pairs.restore a (i%16))
      let fresh := wrap [(Plan.mk a true).block true xs]
      let invalid := wrap [(Plan.mk a false).block true xs]
      for rule in [WindowRule.rfc,.inclusive] do
        let valid := readSeriesFast (Group.profile rule) n fresh
        let missing := readSeriesFast (Group.profile rule) n invalid
        unless valid == some xs && missing.isNone do throw <| IO.userError "book"
        let key := match rule with | .rfc => "rfc" | .inclusive => "inclusive"
        IO.println s!"{a.val},{n},{key},{fresh.length},true,false"
