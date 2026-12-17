import RCompress.Formats.Brotli.Segmentation.CarryScan

namespace Experiments.MDPassStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "mode,incoming,words,positions,active"
  for (op,k) in [Rewrite.ferment,.shift 0].zipIdx do
    for q in [:Segment.width op] do
      let mut active := 0
      for i in [:256] do
        let xs := (List.range 31).map fun j => UInt8.ofNat (i*7+j*j*13+i*j)
        let masks := starts (carry (width op) q (tables op xs))
        unless masks == flags op q xs do throw <| IO.userError "walk"
        for j in [:xs.length] do
          unless masks[j]? == some (ending op q (xs.take j) == 0) do
            throw <| IO.userError "prefix"
        active := active+masks.count true
      IO.println s!"{k},{q},256,{31*256},{active}"

end Experiments.MDPassStudy
