import RCompress.Formats.Brotli.Segmentation.UnitTraffic

namespace Experiments.MECostStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "kind,mode,workload,bytes,sourceReads,privateReads,duplicates,leaders"
  let patterns : List Bytes := [[65],[97],[192,11],[224,21,127],[240,65,0,254],
    [128,255,240,192,224,1,1,248],[97,98,99,100,101,102,221,223,240]]
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for every in [false,true] do
      for (pattern,p) in patterns.zipIdx do
        let mut stored := 0
        let mut direct := 0
        let mut leaders := 0
        for n in [:32] do
          let xs := (List.replicate 32 pattern).flatten.take n
          let data := columns op every true xs
          let fields := data.map List.length
          let volume := Lane.reads op xs
          unless fields.sum == n && volume == (fields.map (fun x => x*x)).sum do
            throw <| IO.userError "volume"
          stored := stored+fields.sum
          direct := direct+volume
          leaders := leaders+data.length-fields.count 0
        IO.println s!"{k},{every},{p},496,{stored},{direct},{direct-stored},{leaders}"

end Experiments.MECostStudy
