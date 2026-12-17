import RCompress.Formats.Brotli.Segmentation.RewriteCells

namespace Experiments.MECellStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "kind,every,length,positions,leaders,silent,total"
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for mode in [false,true] do
      for n in [1:32] do
        let mut leaders := 0
        let mut bytes := 0
        for i in [:64] do
          let xs := (List.range n).map fun j => UInt8.ofNat (127*i+i*j*17+93*j)
          let marks := flags op 0 xs
          let data := xs.toArray
          for j in [:n] do
            let result := cell op mode true data marks.toArray j
            unless result.isEmpty != marks[j]! && result.length ≤ 4 do
              throw <| IO.userError "output"
            if !result.isEmpty then leaders := leaders+1
            bytes := bytes+result.length
        unless bytes == 64*n do throw <| IO.userError "accounting"
        IO.println s!"{k},{mode},{n},{64*n},{leaders},{64*n-leaders},{bytes}"

end Experiments.MECellStudy
