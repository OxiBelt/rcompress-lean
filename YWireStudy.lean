import RCompress.Formats.Zstd.Reverse.ChoiceVectors

open RCompress LZ Wave Zstd Backward Backward.Search

namespace YWireStudy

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

end YWireStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/repeat-joint-vectors"
  IO.FS.createDirAll root
  let sources : List Bytes := [[],[255,0,1,2],List.replicate 9 65,
    List.replicate 4 0 ++ List.replicate 6 1,
    List.replicate 5 0 ++ List.replicate 5 1,
    List.replicate 6 0 ++ List.replicate 4 1,
    [0,2,1,2,0,2,1,2,2,1,2,2,2,2,2],
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 16).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  let mut rev : Wire.Batch := []
  IO.println "name,source,width,kind,frame_bytes,issues,repeats,offset_values,frame_hex"
  for (v,id) in sources.zipIdx do
    for w in [3,4,8] do
      let r := Joined.Request.full v 17 w
      let results := Wire.options Search.baseline (Wire.fresh r)
      unless !results.isEmpty do throw <| IO.userError "empty menu"
      for (a,k) in results.zipIdx do
        let name := s!"case-{id}-w{w}-{k}"
        let wire := Wire.frame r a
        let cost := Wire.framed r a
        let b := Wire.block r a
        unless cost.1 == wire.length && Wire.direct (Wire.fresh r) a == some v do
          throw <| IO.userError "projection"
        YWireStudy.check root name v wire
        rev := (r,a)::rev
        let values := match a with
          | .plain => []
          | .compressed x => offsets (spell x)
        let repeated := values.countP fun v => v ≤ 3
        let codes := String.intercalate "/" (values.map toString)
        IO.println s!"{name},{v.length},{w},{b.kind},{wire.length},{cost.2},{repeated},{codes},{YWireStudy.hex wire}"
  let batch := rev.reverse
  let data := Wire.sources batch
  let joined := Wire.wires batch
  YWireStudy.check root "combined" data joined
  IO.println s!"combined,{data.length},,,{joined.length},,,,{YWireStudy.hex joined}"
