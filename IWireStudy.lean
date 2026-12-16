import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.PriceFrames

open RCompress LZ Wave Zstd Backward Backward.Fuse

namespace IWireStudy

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
    if !v.isEmpty && (Zstd.decode (Group.profile rule) (v.length-1) bytes).isSome then
      throw <| IO.userError "credit"
  save root (id++".bin") v
  save root (id++".zst") bytes

end IWireStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-price-vectors"
  IO.FS.createDirAll root
  let sources : List Bytes := [[],[255,0,1,2],List.replicate 9 65,
    Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 18).map (fun i => UInt8.ofNat (i%4)),
    (List.range 22).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  let mut rev : Fuse.Wire.Batch := []
  let policy (q : Search.Query) : Deferred.Dispatch.Choice :=
    ⟨decide (16 ≤ q.task.source.length),if q.task.width ≤ 4 then 8 else 16⟩
  IO.println "name,source,width,kind,frame_bytes,issues,repeats,offset_values,frame_hex"
  for (v,id) in sources.zipIdx do
    for w in [3,4,8] do
      let r : Joined.Request := ⟨v,17,3,w,12⟩
      let results := Deferred.Dispatch.options policy r
      let other := Deferred.Dispatch.options (fun q => ⟨!(policy q).reduced,12⟩) r
      let prices := results.map (Fuse.Wire.framed r)
      let check := other.map (Fuse.Wire.framed r)
      unless !results.isEmpty && prices.length == check.length && prices.all check.contains &&
          check.all prices.contains do throw <| IO.userError "dispatch"
      for (a,k) in results.zipIdx do
        let name := s!"case-{id}-w{w}-{k}"
        let wire := Fuse.Wire.frame r a
        let cost := Fuse.Wire.framed r a
        let b := Fuse.Wire.finalBlock r a
        unless cost.1 == wire.length && Fuse.Wire.replay (Fuse.Wire.fresh r) a == some v do
          throw <| IO.userError "projection"
        IWireStudy.check root name v wire
        rev := (r,a)::rev
        let values := match a with
          | none => []
          | some ts => Anchor.values initial ts
        let repeated := values.countP fun v => v ≤ 3
        let codes := String.intercalate "/" (values.map toString)
        IO.println s!"{name},{v.length},{w},{b.kind},{wire.length},{cost.2},{repeated},{codes},{IWireStudy.hex wire}"
  let batch := rev.reverse
  let data := Fuse.Wire.sources batch
  let joined := Fuse.Wire.wires batch
  IWireStudy.check root "combined" data joined
  IO.println s!"combined,{data.length},,,{joined.length},,,,{IWireStudy.hex joined}"
