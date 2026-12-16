import RCompress.Formats.Zstd.Joint.PrefixFrontiers

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

namespace ZLinkFrameStudy

def save (root : System.FilePath) (name : String) (data : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨data.toArray⟩

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

end ZLinkFrameStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-prefix-shapes"
  IO.FS.createDirAll root
  let data : List Bytes := [[],List.replicate 27 42,[0,1,2,3],
    (List.range 13).map (fun i => UInt8.ofNat (i%4)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    Experiments.HeaderThreshold.source,
    (List.range 80).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  IO.println "name,width,n,kind,bytes,issues,hex"
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,19,if id == 5 then 131071 else 3,w,131071⟩
      let chosen := Compact.Context.ordered.options r
      let orig := Wire.options boxes r
      unless chosen == Compact.Context.projected.options r &&
          chosen.length == orig.length && (chosen.map (Wire.framed r)).all
            (orig.map (Wire.framed r)).contains do throw <| IO.userError "answers"
      for (x,k) in chosen.zipIdx do
        let name := s!"p{id}-{w}-{k}"
        let wire := Wire.frame r x
        let price := Wire.framed r x
        unless Wire.direct r x == some v && wire.length == price.1 do throw <| IO.userError "replay"
        for rule in [WindowRule.rfc,.inclusive] do
          unless Zstd.decode (Group.profile rule) v.length wire == some v &&
              (v == [] || (Zstd.decode (Group.profile rule) (v.length-1) wire).isNone) do
            throw <| IO.userError "frame"
        ZLinkFrameStudy.save root (name++".bin") v
        ZLinkFrameStudy.save root (name++".zst") wire
        IO.println s!"{name},{w},{v.length},{(Wire.block r x).kind},{price.1},{price.2},{ZLinkFrameStudy.hex wire}"
