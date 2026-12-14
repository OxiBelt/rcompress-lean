import RCompress.Formats.Deflate.IntrinsicFloor
import RCompress.Cost.HeaderRuns
import RCompress.Experiments.TrainPatterns
import RCompress.Formats.Deflate.AliasGate

open RCompress Wire LZ Deflate Deflate.Variant
open RCompress.Deflate.Describe.Obligation

namespace DHFloorStudy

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
  let s := u.literals++u.distances
  let t := v.literals++v.distances
  let h := starts none s
  let universal := relaxed s
  let cost := minimum h
  let rows := Describe.work s + Describe.work t
  IO.println s!"{name},{count258 ts},{h.length},{extent h},{universal},{cost-h.length},{a},{x},{b},{y},{naive},{early.2},{rows}"
  (← IO.getStdout).flush

end DHFloorStudy

def main (args : List String) : IO Unit := do
  IO.println "input,n258,starts,fields,unit_price,correction,floor0,exact0,floor1,exact1,calls83,calls_new,trial_bound"
  if args.isEmpty || args == ["--quick"] then
    for (name,ts) in Dual.Examples.grid do
      if args.isEmpty || ["none-0","none-1","tail-1","tail-64","flat-80"].contains name then
        DHFloorStudy.row name ts
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DHFloorStudy.row ((System.FilePath.mk f).fileName.getD f) ts
