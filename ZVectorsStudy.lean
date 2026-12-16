import RCompress.Formats.Zstd.Joint.FrameVectors

open RCompress LZ Wave Zstd Zstd.Joined Stored

namespace ZVectorsStudy

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

def save (root : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨xs.toArray⟩

def check (root : System.FilePath) (id : String) (v bytes : Bytes) : IO Unit := do
  for rule in [WindowRule.rfc,.inclusive] do
    unless Zstd.decode (Group.profile rule) v.length bytes == some v do
      throw <| IO.userError "decode"
  save root (id++".bin") v
  save root (id++".zst") bytes

end ZVectorsStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/joint-zstd-vectors"
  IO.FS.createDirAll root
  let sources : List Bytes := [[],[1],[0,255,144,0,255,144],List.replicate 36 65,
    (List.range 13).map (fun i => UInt8.ofNat (i%4)),
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 28).map (fun i => UInt8.ofNat ((i+i/9)%3)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    "load/store/load/store/store/load/".toUTF8.data.toList,
    (List.range 72).map (fun i => UInt8.ofNat ((i*i+9*i)%29))]
  let mut rev : Wire.Batch := []
  IO.println "name,source,width,kind,frame_bytes,issues,frame_hex"
  for (v,id) in sources.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,17,3,w,24⟩
      let results := Wire.options Compact.boxes r
      unless !results.isEmpty do throw <| IO.userError "empty menu"
      for (a,k) in results.zipIdx do
        let name := s!"case-{id}-w{w}-{k}"
        let wire := Wire.frame r a
        let cost := Wire.framed r a
        let b := Wire.block r a
        unless cost.1 == wire.length && Wire.direct r a == some v do
          throw <| IO.userError "projection"
        ZVectorsStudy.check root name v wire
        rev := (r,a)::rev
        IO.println s!"{name},{v.length},{w},{b.kind},{wire.length},{cost.2},{ZVectorsStudy.hex wire}"
  let batch := rev.reverse
  let data := Wire.sources batch
  let joined := Wire.wires batch
  ZVectorsStudy.check root "combined" data joined
  IO.println s!"combined,{data.length},,,{joined.length},,{ZVectorsStudy.hex joined}"
