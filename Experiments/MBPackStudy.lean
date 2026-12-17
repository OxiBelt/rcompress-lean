import RCompress.Formats.Brotli.Segmentation.TransitionDigits

namespace Experiments.MBPackStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "radix,digits,codes,reads,highest"
  for d in [2,3,4,5] do
    for k in [:d+1] do
      let mut maximum := 0
      for c in [:d^k] do
        let back := Segment.encode d (digit d c) k
        unless back == c do throw <| IO.userError "index"
        for q in [:k] do
          let x := digit d c q
          unless x < d && x == digit d back q do throw <| IO.userError "position"
        maximum := max maximum back
      IO.println s!"{d},{k},{d^k},{d^k*k},{maximum}"

end Experiments.MBPackStudy
