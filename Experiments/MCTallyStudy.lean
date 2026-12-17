import RCompress.Formats.Brotli.Segmentation.WordCensus

namespace Experiments.MCTallyStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "use,stride,radix,count,levels,selected"
  let pairs := (List.range 13).map fun k => (2^k,2,8192/2^(k+1))
  let axes := [(1,3),(3,3),(9,3),(27,4),(108,4),(432,4),(1728,4)].map
    fun (s,d) => (s,d,Joint.cap/(s*d))
  for (group,i) in [pairs,axes].zipIdx do
    for (s,d,n) in group do
      let bits := repeatMask s d n
      unless bits == stripe s d n && Joint.pop 13 bits == s*n &&
          n < 2^(steps n) && (n == 0 || 2^(steps n-1) ≤ n) do
        throw <| IO.userError "doubling"
      IO.println s!"{i},{s},{d},{n},{steps n},{s*n}"

end Experiments.MCTallyStudy
