import RCompress.Algorithms.Reservation.BackwardsPlan

namespace Experiments.NOPathStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "v,d,h,p,events,slotWrites,root,lastParent"
  for v in [0,1,2,3,4,511,32768,131072] do
    for (d,h,b) in [(1,1,2),(8,9,17),(2,3,5),(1,2,3),(1,3,3),(1,8,10)] do
      let xs := forward h b d v
      let mut x := 0
      for y in xs do
        unless x < y && parent h b d y == x && decide (Fits h b d x y) do
          throw <| IO.userError "edge"
        x := y
      unless x == v && xs.length ≤ v && xs.reverse == Inverse.path h b d v do
        throw <| IO.userError "end"
      IO.println s!"{v},{d},{h},{b},{xs.length},{xs.sum},{xs.headD 0},{top xs.reverse.tail}"

end Experiments.NOPathStudy
