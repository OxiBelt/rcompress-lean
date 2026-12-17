import RCompress.Formats.Container.Profiles.EditWitness

namespace Experiments.NKProbeStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "bytes,leadingEmpty,packets,inspected,changedBytes,remainingState"
  for n in [0,1,2,3,4,5,6,7,8,32,64,256,4096,65536] do
    for holes in [0,1,5,32,256] do
      let xs := (List.range n).map (fun i => (i*7+3).toUInt8)
      let parts := List.replicate holes [] ++ (xs.take 7).map (fun b => [b]) ++ [xs.drop 7]
      let fee := Profiles.cost 5 parts
      let out := (carry 5 parts).flatten
      let changed := ((xs.zip out).filter (fun z => z.1 != z.2)).length
      unless fee == min 5 n && changed == (if 5 ≤ n then 1 else 0) &&
          (Profiles.convert (xs++[1,2,3,4,5])).drop n == (edit (5-n) [1,2,3,4,5]).1 do
        throw <| IO.userError "position fee"
      IO.println s!"{n},{holes},{parts.length},{fee},{changed},{5-n}"

end Experiments.NKProbeStudy
