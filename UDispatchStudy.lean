import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredWire

open RCompress LZ Wave Zstd Backward Backward.Fuse

namespace UDispatchStudy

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

end UDispatchStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-deferred-vectors"
  IO.FS.createDirAll root
  let sources : List Bytes := [[],[255,0,1,2],List.replicate 9 65,
    Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 18).map (fun i => UInt8.ofNat (i%4)),
    (List.range 16).map (fun i => UInt8.ofNat (i%3))]
  let mut rev : Fuse.Wire.Batch := []
  IO.println "name,source,width,kind,frame_bytes,issues,repeats,offset_values,frame_hex"
  for (v,id) in sources.zipIdx do
    for w in [3,4,8] do
      let r : Joined.Request := ⟨v,17,3,w,12⟩
      let results := Fuse.Wire.options Deferred.Bank.initialPlans (Fuse.Wire.fresh r)
      unless !results.isEmpty && results == Deferred.batch r do throw <| IO.userError "empty menu"
      for (a,k) in results.zipIdx do
        let name := s!"case-{id}-w{w}-{k}"
        let wire := Fuse.Wire.frame r a
        let cost := Fuse.Wire.framed r a
        let b := Fuse.Wire.finalBlock r a
        unless cost.1 == wire.length && Fuse.Wire.replay (Fuse.Wire.fresh r) a == some v do
          throw <| IO.userError "projection"
        UDispatchStudy.check root name v wire
        rev := (r,a)::rev
        let values := match a with
          | none => []
          | some ts => Anchor.values initial ts
        let repeated := values.countP fun v => v ≤ 3
        let codes := String.intercalate "/" (values.map toString)
        IO.println s!"{name},{v.length},{w},{b.kind},{wire.length},{cost.2},{repeated},{codes},{UDispatchStudy.hex wire}"
  let batch := rev.reverse
  let data := Fuse.Wire.sources batch
  let joined := Fuse.Wire.wires batch
  UDispatchStudy.check root "combined" data joined
  IO.println s!"combined,{data.length},,,{joined.length},,,,{UDispatchStudy.hex joined}"
