import RCompress.Formats.Deflate.ShortGate
import RCompress.Cost.HeaderRuns
import RCompress.Experiments.TrainPatterns
import RCompress.Formats.Deflate.AliasGate

open RCompress Wire LZ Deflate Deflate.Variant
open RCompress.Deflate.Describe.Obligation

namespace DHeavyStudy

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
  let l := proposed u
  let r := proposed v
  let one := Race.order p l r (Race.start p l r) x y
  let count := if count258 ts == 0 then 1 else one.2
  unless lo ≤ l && hi ≤ r && l ≤ x && r ≤ y && one.1 == reference &&
      count ≤ n do throw <| IO.userError "mandatory"
  let runs := Describe.Obligation.list (u.literals++u.distances)
  let decision := if count258 ts == 0 then false else Race.start p l r
  IO.println s!"{name},{count258 ts},{runs.length},{lo},{l},{x},{hi},{r},{y},{n},{count},{decision},{p.normal},{p.merged}"
  (← IO.getStdout).flush

end DHeavyStudy

def main (args : List String) : IO Unit := do
  IO.println "input,n258,forced,prior0,floor0,exact0,prior1,floor1,exact1,prior_calls,calls,merged_first,cost0,cost1"
  if args.isEmpty || args == ["--quick"] then
    for (name,ts) in Dual.Examples.grid do
      if args.isEmpty || ["none-0","none-1","tail-1","tail-64","flat-80"].contains name then
        DHeavyStudy.row name ts
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DHeavyStudy.row ((System.FilePath.mk f).fileName.getD f) ts
