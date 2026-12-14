import RCompress.Algorithms.BudgetFields
import RCompress.Formats.Brotli.InspectBudget
import RCompress.Experiments.Shared
import RCompress.Formats.Brotli.MetadataEcho

open RCompress Brotli Resize Retention
namespace BClipStudy

def oracle (m : Observe.Measurement (List Site)) (d : Nat) :=
  let a := m.source.size
  m.state.foldl (fun p site => Budget.join (observe a d site) p) {} |>.compact d

def verify (t : ContextTables) (d : Sources) (limit : Nat) (xs : Bytes) :
    IO (Option (Report × Bytes × List Site)) := do
  let base := decode t d true limit xs
  let sample := Observe.log t d true limit xs
  let hit := Retention.inspect t d true limit xs
  unless hit.map Prod.snd == base && sample.map Observe.Measurement.decoded == base do
    throw <| IO.userError "acceptance"
  let some (p,bytes) := hit | return none
  let some raw := sample | throw <| IO.userError "log"
  unless p.budget == oracle raw d.lz.size && p.leading == raw.leading &&
      p.source == raw.source && Retention.unpack p.budget.pack == p.budget do
    throw <| IO.userError "summary"
  return some (p,bytes,raw.state.reverse)

def row (s : Standard) (d : Sources) (name : String) (xs : Bytes) (n : Nat)
    (cuts : Bool) (expected : Option Bytes := none) : IO Unit := do
  let some (p,out,sites) ← verify s.context d n xs | throw <| IO.userError s!"rejected {name}"
  unless out.length == n && expected.all (· == out) do throw <| IO.userError ("wrong output " ++ name)
  let a := p.source.size
  let mut classes := Array.replicate 3 0
  for site in sites do
    let kind := match address d.lz.size a site with
      | .history _ => 0 | .shared _ => 1 | .word _ => 2
    classes := classes.modify kind (·+1)
  let mut count := 0
  if cuts then
    for k in [0,n-1,n,n+1] do
      for j in [:xs.length+1] do
        let _ ← verify s.context d k (xs.take j)
        count := count+1
  let some least := p.budget.least a d.lz.size a | throw <| IO.userError "minimum"
  unless sites.all (fun site => decide (address d.lz.size a site = address least a site)) do
    throw <| IO.userError "admission"
  if least > 0 && sites.all (fun site => decide (address d.lz.size a site = address (least-1) a site)) then
    throw <| IO.userError "not minimal"
  IO.println s!"{name},{n},{xs.length},{p.source.bits},{d.lz.size},{p.budget.window},{p.budget.retained},{least},{classes[0]!},{classes[1]!},{classes[2]!},{count}"
  (← IO.getStdout).flush

def synthetic (s : Standard) : IO Unit := do
  let raw := (List.range 129).map Nat.toUInt8
  let standard := Brotli.ordinary s
  let d := {standard with lz := raw.toArray}
  let custom := {Experiments.SharedVectors.custom with lz := raw}
  for k in [1,2,3,4,65,127,128,129] do
    for n in [2,5,130] do
      row s d s!"dict-{k}-{n}" (Shared.One.emit n k n) n true
  for k in [1,2,4] do
    row s d s!"spill-{k}" (Experiments.SharedVectors.cross (3+k)) 7 true
  let incorrect ← verify s.context (custom.compile s) 6 (Shared.One.emit 4 130 4)
  unless incorrect.isNone do throw <| IO.userError "transform size"
  for (k,word) in [(1,"(ijkl)"),(2,"(mnop)"),(3,"jjkl"),(5,"hijk"),(9,"abcd"),(11,"time")] do
    let want := word.toUTF8.toList
    row s (custom.compile s) s!"word-{k}" (Shared.One.emit want.length (129+k) 4)
      want.length true (some want)
  for w in [10,16,17,24] do
    row s d s!"echo-{w}" (Meta.emit ⟨w,false⟩ [1,2,3] 9 [0] [1,0]) 12 true
  row s d "raw" (store raw) raw.length true (some raw)

end BClipStudy

def main (args : List String) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.println "input,output,wire,bits,seed,window_floor,seed_floor,minimum,history,shared,word,cuts"
  if args.isEmpty then return ← BClipStudy.synthetic std
  let src ← IO.FS.readBinFile ".research-cache/clip-in/base.raw"
  let d := {Brotli.ordinary std with lz := src.data}
  for file in args do
    let expected := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["6","11"] do
      let key := name ++ "." ++ q
      let bytes := (← IO.FS.readBinFile (".research-cache/clip-in/" ++ key ++ ".br")).toList
      BClipStudy.row std d key bytes expected.length false (some expected)
