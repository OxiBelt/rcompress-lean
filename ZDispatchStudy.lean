import RCompress.Cost.DispatchLimit
import RCompress.Formats.Zstd.NeedExamples

open RCompress Zstd Retarget

namespace ZDispatchStudy

def g : Goal := ⟨httpMax,none⟩

def synthetic : IO Unit := do
  IO.println "blocks,bytes,output,window,offers,segment"
  for n in [0,1,3,63,64,255,1023,2047] do
    let bytes := Dispatch.input n
    let k := 131072*(n+1)
    let some report := Dispatch.checked http g k bytes | throw <| IO.userError "missing plan"
    let req := report.request
    let heads := report.headers (preserve (some k))
    unless req.need == 131072 && req.count == k && heads.length > 0 &&
        (Dispatch.checked http g (k-1) bytes).isNone do throw <| IO.userError "cap"
    let single := heads.any fun r => r.desc.single
    unless single == decide (k ≤ httpMax) do throw <| IO.userError "single"
    IO.println s!"{n+1},{bytes.length},{k},{req.need},{heads.length},{single}"
  for invalid in [[],[1,2,3],plainHeader.bytes ++ Projection.noBook.bytes,
      Expansion.emptySkip,(encodePlain [0]).dropLast] do
    if (Dispatch.checked http g 32 invalid).isSome then throw <| IO.userError "bad source"

def report (k : Nat) (wire : Bytes) := (Dispatch.checked http g k wire).map Plan.request

def corpus (file : String) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  let n := (← IO.FS.readBinFile file).size
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (z,_) := separate wire | throw <| IO.userError "input"
    let checkFree := ({ plainHeader with wd := 104 } : RawHeader).bytes ++ z.blocks.flatMap Block.bytes
    let some original := report n wire | throw <| IO.userError "original"
    let some geometry := report n checkFree | throw <| IO.userError "geometry"
    unless original.count == n && geometry == { original with checksum := false } do
      throw <| IO.userError "geometry mismatch"
    for data in [wire,checkFree] do
      unless (report (n-1) data).isNone && report n data ==
          (Fused.checked http g n data).map Plan.request do
        throw <| IO.userError "credit"
    if z.header.checksum then
      let bad := wire.set (wire.length-1) ((wire.getLast?.getD 0) ^^^ 1)
      unless (report n bad).isNone do throw <| IO.userError "hash"
    IO.println s!"{name},{mode},{n},{z.header.checksum},{original.need},{if z.header.checksum then n else 0},0"

end ZDispatchStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZDispatchStudy.synthetic
  IO.println "input,mode,n,checksum,robust,hash_input,variant_hash_input"
  for file in args do ZDispatchStudy.corpus file
