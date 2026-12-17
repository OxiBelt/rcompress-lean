import RCompress.Algorithms.Checkpoint.Variable.LengthInverse

namespace Experiments.NGInvertStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "minimum,maximum,codes,checked,exhaustive,minDecoded,maxDecoded"
  for s in [0,1,2,3,4,8] do
    for d in [0,1,2,3,4,8] do
      let total := Variable.count s d
      let trials := if total ≤ 65793 then total else 257
      let mut shortest := s+d
      let mut longest := 0
      for i in [0:trials] do
        let v := i*(total-1)/(trials-1)
        let bs := unnumber s d v
        unless number s bs == v && s ≤ bs.length && bs.length ≤ s+d do
          throw <| IO.userError "dense numbering"
        shortest := min shortest bs.length
        longest := max longest bs.length
      for t in [0:d+1] do
        for k in [offset s t,Variable.count s t-1] do
          unless (unnumber s d k).length == s+t do throw <| IO.userError "change of length"
      IO.println s!"{s},{s+d},{total},{trials},{total==trials},{shortest},{longest}"

end Experiments.NGInvertStudy
