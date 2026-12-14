import RCompress.Formats.Brotli.ChangeMode
import RCompress.Formats.Brotli.MetadataEcho
import RCompress.Experiments.ControlStream

open RCompress Wire Brotli Bridge
namespace BJointStudy

def pool (rows : List Row) := rows.filterMap fun r => match r.data with
  | .coded p _ => some p
  | _ => none

def run (std : Standard) (dir : System.FilePath) (id : String) (b : Bool) (target : Window)
    (xs expected : Bytes) (cuts : Bool) : IO Unit := do
  let t := std.context
  let d := Brotli.ordinary std
  let n := expected.length
  let some source := decode t d b n xs | throw <| IO.userError ("source " ++ id)
  unless source == expected do throw <| IO.userError "source bytes"
  let some p := parse t d b n xs | throw <| IO.userError ("unsupported " ++ id)
  unless p.history.bytes.toList == expected && p.source.large == b do
    throw <| IO.userError ("source grammar " ++ id)
  let file := serialize target p.rows
  let some q := parse t d target.large n file | throw <| IO.userError ("target " ++ id)
  unless p.history == q.history && q.source == target && p.demand == q.demand &&
      serialize p.source q.rows == xs && decode t d target.large n file == some expected do
    throw <| IO.userError ("inverse " ++ id)
  unless p.Allows target.large target do throw <| IO.userError "eligibility"
  if cuts then
    unless convert t d b target.large n target xs == some file &&
        convert t d target.large b n p.source file == some xs do
      throw <| IO.userError "two conversions"
    if n > 0 then
      unless (parse t d b (n-1) xs).isNone do throw <| IO.userError "credit"
    unless (convert t d b false n ⟨25,true⟩ xs).isNone do throw <| IO.userError "policy"
    if xs.length < 400 then
      for i in [:xs.length] do
        unless (parse t d b n (xs.take i)).isNone do throw <| IO.userError "cut"
  let books := pool p.rows
  let codes := (books.map fun a => a.books.length).sum
  let simple := (books.map fun a => identifiers a.plans).sum
  let extra := (books.map Transfer.growth).sum
  IO.FS.writeBinFile (dir / (id ++ ".br")) ⟨file.toArray⟩
  IO.FS.writeBinFile (dir / (id ++ ".bin")) ⟨expected.toArray⟩
  IO.println s!"{id},{b},{p.source.bits},{target.bits},{n},{xs.length},{file.length},{p.rows.length},{p.demand},{books.length},{codes},{simple},{extra}"
  (← IO.getStdout).flush

def examples (s : Standard) (dir : System.FilePath) : IO Unit := do
  for b in [false,true] do
    let target := Limit.Peak.startWindow (!b)
    run s dir s!"peak-{b}" b target (Extreme.wire b) Limit.Peak.source true
  for w in [10,16,17,18,24] do
    let msg := [65,66,67]
    let xs := Meta.emit ⟨w,false⟩ msg 987 [77,78] [99]
    run s dir s!"echo-{w}" false ⟨25,true⟩ xs (msg ++ LZ.periodic msg 3 987) true
  for n in [0,1,7,15] do
    let xs := (List.range n).map Nat.toUInt8
    run s dir s!"raw-{n}" false ⟨25,true⟩ (store xs) xs true

end BJointStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "input,large,original,target,output,before,after,blocks,demand,coded,books,simple,header_delta"
  if files.isEmpty then return ← BJointStudy.examples std dir
  for file in files do
    let data := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["0","4","6","11"] do
      let raw := (← IO.FS.readBinFile (file ++ "." ++ q ++ ".br")).toList
      BJointStudy.run std dir (name ++ "." ++ q) false ⟨25,true⟩ raw data false
    for w in ["25","30"] do
      let key := name ++ "." ++ w
      let raw := (← IO.FS.readBinFile (".research-cache/bjoint-in/" ++ key ++ ".br")).toList
      BJointStudy.run std dir key true ⟨24,false⟩ raw data false
