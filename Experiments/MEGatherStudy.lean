import RCompress.Formats.Brotli.Segmentation.UniqueReadback

namespace Experiments.MEGatherStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "operation,mode,bytes,words,ready,errors"
  for (op,k) in [Rewrite.ferment,.shift 0,.shift 1,.shift 32768,.shift 65535].zipIdx do
    for every in [false,true] do
      for n in [0,1,2,3,4,7,15,16,31,32,63] do
        let mut ready := 0
        for x in [:128] do
          let word := (List.range n).map fun j => UInt8.ofNat (x*19+j*213+x*j)
          let flags := prefixFlags op 0 word
          let buffer := (Pieces.stage op every true word flags).toArray
          let result := shuffled op every word
          unless result == applyUnits op every word do throw <| IO.userError "assembly"
          for i in [:n] do
            let r := Pieces.read buffer flags.toArray i
            unless r.isSome && r == result[i]? do throw <| IO.userError "unfilled"
            ready := ready+1
        IO.println s!"{k},{every},{n},128,{ready},0"

end Experiments.MEGatherStudy
