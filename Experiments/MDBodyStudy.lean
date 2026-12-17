import RCompress.Formats.Brotli.Segmentation.UnitFragment

namespace Experiments.MDBodyStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "kind,every,first,length,leaders,short,changed"
  for (op,j) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for every in [false,true] do
      for first in [false,true] do
        for n in [1:9] do
          let mut changed := 0
          let mut short := 0
          for x in [:256] do
            let xs := (List.range n).map (fun i => UInt8.ofNat (x+i*73))
            let width := amount op xs
            let piece := xs.take width
            let y := emit op every first piece
            let expected := walk op every first xs
            if piece.length < width then short := short+1
            if y != piece then changed := changed+1
            unless expected == y ++ walk op every false (xs.drop width) &&
                (piece.length == width || y == piece) do throw <| IO.userError "fragment"
          IO.println s!"{j},{every},{first},{n},256,{short},{changed}"

end Experiments.MDBodyStudy
