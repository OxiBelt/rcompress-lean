import RCompress.Formats.Brotli.Segmentation.PerWordFlags

namespace Experiments.MGWordStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "layout,base,requests,parameterChanges,outputBytes,cache"
  let inputs : List Bytes := [[65,66,67,68],[240,245,97,65,192,0,240],
    List.replicate 31 225,List.replicate 33 192]
  for (layout,id) in [Tile.Layout.compact,.flat].zipIdx do
    for xs in inputs do
      let stored := Tile.build layout xs
      let mut changed := 0
      let mut written := 0
      for p in [:65536] do
        let after := stored.apply (.shift p) true
        unless after == applyUnits (.shift p) true xs do throw <| IO.userError "shift"
        if after != xs then changed := changed+1
        written := written+after.length
      let ts := (List.range 255).toArray.map fun p =>
        Transform.mk [33] (.all (.shift (257*p))) [34,35]
      let rows := Tile.many layout xs ts
      unless rows == ts.map (fun t => t.run xs) do throw <| IO.userError "rows"
      IO.println s!"{id},{xs.length},65536,{changed},{written},{decide (xs.length ≤ 32)}"

end Experiments.MGWordStudy
