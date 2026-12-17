import RCompress.Algorithms.Reservation.InverseDepth

namespace Experiments.NOLogStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "v,d,h,p,events,inverseBound,halfBound,writeTotal"
  for v in [0,1,2,3,32768,2^23,2^24-16,2^32-1,2^62-16,2^64,2^127+1] do
    for (d,h,b) in [(64,65,129),(16,17,33),(2,3,5),(1,2,3),(1,3,3),(1,5,7),(1,8,10)] do
      let xs := forward h b d v
      let a := Inverse.factor h b d
      let cap := min v (Joint.depth a d v)
      let half := if a ≥ 2*d then v.log2+1 else v
      unless xs.length ≤ cap && xs.length ≤ half && top xs.reverse == v do
        throw <| IO.userError "depth"
      IO.println s!"{v},{d},{h},{b},{xs.length},{cap},{half},{xs.sum}"

end Experiments.NOLogStudy
