import RCompress.Formats.Brotli.Segmentation.PathFrontiers

namespace Experiments.MEProfileStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "mode,family,length,route,reads,staging,stages,efficient"
  let patterns : List Bytes := [[97],[128],[192,255],[224,17,255],[240,254,41,192],
    [65,66,67,240,1,2,3,247,255,192,192],[224,1,2,3,192,192,97,97]]
  for (op,k) in [Rewrite.ferment,.shift 1].zipIdx do
    for (pattern,u) in patterns.zipIdx do
      for n in [1,3,4,7,8,12,15,16,24,28,31] do
        let data := (List.replicate 31 pattern).flatten.take n
        let kept := Pieces.frontier op data
        unless !kept.isEmpty do throw <| IO.userError "frontier"
        for (r,i) in (Pieces.choices op).zipIdx do
          let price := Pieces.charge op data r
          unless Pieces.issue r op data == applyUnits op true data &&
              (kept.contains r || kept.any fun p =>
                decide ((Pieces.charge op data p).beats price)) do
            throw <| IO.userError "variant"
          IO.println s!"{k},{u},{n},{i},{price.fragments},{price.staging},{price.span},{kept.contains r}"

end Experiments.MEProfileStudy
