import RCompress.Formats.Deflate.QuietGate
import RCompress.Cost.HeaderRuns
import RCompress.Experiments.TrainPatterns
import RCompress.Formats.Deflate.AliasGate

open RCompress Wire LZ Deflate Deflate.Variant
open RCompress.Deflate.Describe.Obligation

namespace DHPairStudy

def row (name : String) (ts : List Token) : IO Unit := do
  let u := Learn.book false ts
  let v := Learn.book true ts
  let p := Dual.rates ts
  let x := (Dual.code u).length
  let y := (Dual.code v).length
  let a := score u
  let b := score v
  let reference := Race.select p x y
  let early := Race.order p a b (Race.start p a b) x y
  let naive := Race.budget p 83 83 x y
  unless a ≤ x && b ≤ y && early.1 == reference && early.2 ≤ naive do
    throw <| IO.userError "screen"
  let lo := refined u
  let hi := refined v
  let task := Race.order p lo hi (Race.start p lo hi) x y
  let n := if count258 ts == 0 then 1 else task.2
  unless lo ≤ x && hi ≤ y && a ≤ lo && b ≤ hi && task.1 == reference &&
      n ≤ task.2 && task.2 ≤ early.2 && (count258 ts != 0 || reference == .strict) do
    throw <| IO.userError "floor"
  let runs := changes none (u.literals++u.distances)
  IO.println s!"{name},{count258 ts},{runs.length},{runs.count 0},{a},{lo},{x},{b},{hi},{y},{early.2},{task.2},{n}"
  (← IO.getStdout).flush

end DHPairStudy

def main (args : List String) : IO Unit := do
  IO.println "input,n258,runs,zeros,positive0,revised0,exact0,positive1,revised1,exact1,calls0,calls1,skip_identical"
  if args.isEmpty || args == ["--quick"] then
    for (name,ts) in Dual.Examples.grid do
      if args.isEmpty || ["none-0","none-1","tail-1","tail-64","flat-80"].contains name then
        DHPairStudy.row name ts
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DHPairStudy.row ((System.FilePath.mk f).fileName.getD f) ts
