import RCompress.Formats.Brotli.Segmentation.SkipCounter

namespace Experiments.MBMoveStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "operation,bytes,states,words,transitions,nonzero"
  for (op,j) in [Rewrite.ferment,.shift 0,.shift 32768].zipIdx do
    for n in [:32] do
      let mut carry := 0
      for i in [:256] do
        let xs := (List.range n).map fun k => UInt8.ofNat (i+37*k+11*k*k)
        let s := Segment.trace op xs
        unless Segment.trace op (s.map leader) == s do throw <| IO.userError "spec"
        for q in [:width op] do
          let t := Segment.run q s
          unless t < width op && t == Segment.run (Segment.run q (s.take (n/2))) (s.drop (n/2)) do
            throw <| IO.userError "state"
          if t != 0 then carry := carry+1
      IO.println s!"{j},{n},{width op},256,{width op*256},{carry}"

end Experiments.MBMoveStudy
