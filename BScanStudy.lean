import RCompress.Experiments.PairMeta
import RCompress.Formats.Brotli.MinWindow
import RCompress.Formats.Brotli.MetadataEcho

open RCompress Brotli Resize

namespace BScanStudy

def run (s : Standard) (dir : System.FilePath) (name : String) (expected input : Bytes)
    (shared cuts : Bool) : IO Unit := do
  let d := ordinary s
  let k := expected.length
  let some (p,out) := capture s.context d shared k input | throw <| IO.userError s!"source {name}"
  unless expected == out do throw <| IO.userError "wrong bytes"
  let fresh := p.minimum
  let plan := p.patch input fresh 64
  let adjusted := plan.apply input.toArray
  let some (q,replay) := capture s.context d shared k adjusted
    | throw <| IO.userError s!"target {name}"
  unless replay == out && q.original == fresh && q.demand == p.demand &&
      decode s.context d shared k adjusted == some out &&
      adjusted.length == p.price input.length fresh &&
      (adjusted.drop plan.prefixBytes.length == input.drop plan.skip) do
    throw <| IO.userError "rewrite"
  if k != 0 && (capture s.context d shared (k-1) input).isSome then
    throw <| IO.userError "credit"
  if cuts then
    for j in [:input.length] do
      let xs := input.take j
      let predicted := (capture s.context d shared k xs).map Prod.snd
      unless predicted == decode s.context d shared k xs do
        throw <| IO.userError "cut"
    unless minimize s.context d shared k 7 input == some adjusted do
      throw <| IO.userError "schedule"
  IO.FS.writeBinFile (dir / (name ++ ".br")) ⟨adjusted.toArray⟩
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨out.toArray⟩
  IO.println s!"{name},{k},{input.length},{adjusted.length},{p.original.bits},{fresh.bits},{p.demand},{p.leading},{plan.skip},{plan.prefixBytes.length},{input.length-plan.skip}"
  (← IO.getStdout).flush

def examples (s : Standard) (dir : System.FilePath) : IO Unit := do
  for n in [0,1,8,17,255] do
    let data := (List.range n).map Nat.toUInt8
    run s dir s!"stored-{n}" data (store data) false true
  for w in [10,16,17,18,24] do
    let msg := [65,66,67]
    let wire := Meta.emit ⟨w,false⟩ msg 987 [77,78] [99]
    run s dir s!"echo-{w}" (msg ++ LZ.periodic msg 3 987) wire false true
  for k in [10,24,30,62] do
    let x := [4,5,6]
    run s dir s!"large-{k}" x (rawThenMetadata ⟨k,true⟩ x [8]) true true

end BScanStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory"
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "input,output,old_bytes,new_bytes,old_bits,new_bits,demand,first,taken,written,retained"
  if files.isEmpty then return ← BScanStudy.examples s dir
  for file in files do
    let data := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["0","4","6","11"] do
      let raw := (← IO.FS.readBinFile (file ++ "." ++ q ++ ".br")).toList
      BScanStudy.run s dir (name ++ "." ++ q) data raw false false
