import RCompress.Formats.Brotli.Segmentation.CellPartition

namespace Experiments.MESplitStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "operation,mode,width,words,entries,active,empty,core"
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for mode in [false,true] do
      for n in [0,1,2,3,4,8,16,25,31] do
        let mut leaders := 0
        let mut core := 0
        for x in [:128] do
          let xs := (List.range n).map fun i => UInt8.ofNat (x+i*i*23+i*67)
          let data := columns op mode true xs
          let occupied := data.map fun p => !p.isEmpty
          unless data.length == n && occupied == flags op 0 xs &&
              data.flatten == applyUnits op mode xs do throw <| IO.userError "pieces"
          leaders := leaders+occupied.count true
          core := core+data.flatten.length
        IO.println s!"{k},{mode},{n},128,{128*n},{leaders},{128*n-leaders},{core}"

end Experiments.MESplitStudy
