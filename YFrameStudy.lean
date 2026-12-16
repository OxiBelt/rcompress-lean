import RCompress.Formats.Zstd.Reverse.ChoiceFrames

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "case,n,width,ordinal,kind,wire,issues,window_rules,short_refusals"
  let data : List Bytes := [[],[0],[1,2,3,4],List.replicate 11 1,
    (List.range 13).map (fun k => UInt8.ofNat (k%4)),
    (List.range 15).map (fun k => UInt8.ofNat (k%4)),
    (List.range 15).map (fun i => UInt8.ofNat ((i+i/9)%3)),
    (List.range 16).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for w in [2,4,8] do
      let r : Joined.Request := ⟨v,17,3,w,24⟩
      let opts := Wire.options Search.baseline (Wire.fresh r)
      unless !opts.isEmpty do throw <| IO.userError "offer"
      for (a,k) in opts.zipIdx do
        let wire := Wire.frame r a
        let (n,issues) := Wire.framed r a
        unless n == wire.length && n ≤ v.length+9 &&
            Wire.direct (Wire.fresh r) a == some v do throw <| IO.userError "size"
        let mut refused := 0
        for mode in [WindowRule.rfc,.inclusive] do
          unless Zstd.decode (Group.profile mode) v.length wire == some v do
            throw <| IO.userError "roundtrip"
          if v != [] then
            unless (Zstd.decode (Group.profile mode) (v.length-1) wire).isNone do
              throw <| IO.userError "over output"
            refused := refused+1
        IO.println s!"{id},{v.length},{w},{k},{(Wire.block r a).kind},{n},{issues},2,{refused}"
