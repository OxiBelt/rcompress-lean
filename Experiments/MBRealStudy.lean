import RCompress.Formats.Brotli.Segmentation.LegalStates

namespace Experiments.MBRealStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "kind,length,words,bytes,bits,summaries,reads"
  for (op,k) in [Rewrite.ferment,.shift 0,.shift 32768].zipIdx do
    for n in [:32] do
      let mut seen := []
      let mut reads := 0
      let available := states (width op) n
      for i in [:512] do
        let xs := (List.range n).map fun j => UInt8.ofNat (i*7+j*67+(i*j*17)+j*j)
        let c := (Segment.record op xs).val
        unless c < 2^Segment.bits op && available.contains c &&
          Segment.merge (width op) (Segment.summary op (xs.take (n/2)))
            (Segment.summary op (xs.drop (n/2))) == c do throw <| IO.userError "actual"
        seen := c::seen
        for q in [:width op] do
          unless digit (width op) c q == ending op q xs do throw <| IO.userError "outcome"
          reads := reads+1
      IO.println s!"{k},{n},512,{n*512},{Segment.bits op},{seen.eraseDups.length},{reads}"

end Experiments.MBRealStudy
