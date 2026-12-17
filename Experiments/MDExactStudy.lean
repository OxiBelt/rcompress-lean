import RCompress.Formats.Brotli.Segmentation.ScalarAgreement

namespace Experiments.MDExactStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "operation,mode,bytes,words,changed,rounds"
  let ops := [Rewrite.ferment,.shift 0,.shift 1,.shift 127,.shift 32767,.shift 32768,.shift 65535]
  for (op,id) in ops.zipIdx do
    for mode in [false,true] do
      for n in [:32] do
        let mut changed := 0
        for x in [:128] do
          let xs := (List.range n).map fun i => UInt8.ofNat (x*17+61*i*x+3*i*i)
          let direct := applyUnits op mode xs
          unless Lane.vector op mode xs == direct && Lane.dispatch op mode xs == direct do
            throw <| IO.userError "scalar"
          if xs != direct then changed := changed+1
        let stages := if mode then (account (height n) n).stages else 0
        IO.println s!"{id},{mode},{n},128,{changed},{stages}"

end Experiments.MDExactStudy
