import RCompress.Formats.Brotli.Segmentation.OrderedFragments

namespace Experiments.MEFlattenStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "operation,mode,words,bytes,marked,gathered,emitted"
  for (op,i) in [Rewrite.ferment,.shift 0,.shift 1,.shift 127,.shift 32768,.shift 65535].zipIdx do
    for every in [false,true] do
      let mut bytes := 0
      let mut emitBytes := 0
      let mut gather := 0
      let mut marked := 0
      for n in [:32] do
        for k in [:64] do
          let data := (List.range n).map fun j => UInt8.ofNat (k*3+j*17+k*j*j)
          let result := Pieces.packed op every data
          unless result == applyUnits op every data && result == Lane.vector op every data do
            throw <| IO.userError "ordered fragments"
          marked := marked+(flags op 0 data).count true
          bytes := bytes+n
          emitBytes := emitBytes+result.length
          gather := gather+Lane.reads op data
      IO.println s!"{i},{every},2048,{bytes},{marked},{gather},{emitBytes}"

end Experiments.MEFlattenStudy
