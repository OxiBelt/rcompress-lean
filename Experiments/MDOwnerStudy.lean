import RCompress.Formats.Brotli.Segmentation.LastLeader

namespace Experiments.MDOwnerStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "kind,bytes,queries,leader,backOne,backTwo,backThree"
  for (op,k) in [Rewrite.ferment,.shift 0].zipIdx do
    for n in [1:32] do
      let mut seen := Array.replicate 4 0
      for x in [:128] do
        let data := (List.range n).map fun j => UInt8.ofNat (x*13+199*j+37*j*j)
        let marks := flags op 0 data
        for i in [:n] do
          let best := ((List.range (i+1)).filter fun j => marks[j]?.getD false).getLast?
          let j := owner marks i
          unless best == some j && i-j < 4 do throw <| IO.userError "owner"
          seen := seen.modify (i-j) (·+1)
      IO.println s!"{k},{n},{n*128},{seen[0]!},{seen[1]!},{seen[2]!},{seen[3]!}"

end Experiments.MDOwnerStudy
