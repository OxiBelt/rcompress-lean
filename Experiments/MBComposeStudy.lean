import RCompress.Formats.Brotli.Segmentation.TableComposition

namespace Experiments.MBComposeStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "states,pairs,reads,commuting,sameRange"
  for d in [1,2,3,4] do
    let mut commuting := 0
    let mut range := 0
    for a in [:d^d] do
      for b in [:d^d] do
        let c := Segment.merge d a b
        if c == Segment.merge d b a then commuting := commuting+1
        if c < d^d then range := range+1
        for q in [:d] do
          unless digit d c q == digit d b (digit d a q) do
            throw <| IO.userError "merge"
    IO.println s!"{d},{d^d*d^d},{d^d*d^d*d},{commuting},{range}"

end Experiments.MBComposeStudy
