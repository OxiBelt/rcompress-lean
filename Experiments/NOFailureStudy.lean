import RCompress.Algorithms.Reservation.ExcessGrowth

namespace Experiments.NOFailureStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "h,p,r,v,direct,guessWrites,bestWrites,guessEvents,bestEvents,firstCostFailure"
  for (h,b,r) in [(5,6,4),(3,4,4),(4,4,4),(4,5,4),(6,7,5)] do
    let q := fixed h b r
    for v in [0:65] do
      let xs := Inverse.path h b 1 v
      let some ys := Plan.solve q v | throw <| IO.userError "feasible"
      let mut stopped := 0
      for n in [1:v+1] do
        if (atDemand n xs).writes > r*n then
          stopped := n
          break
      let ok := accepts q xs
      unless ok == (stopped == 0) && (ok == (xs == ys)) && (v > 4 || ok) do
        throw <| IO.userError "classification"
      IO.println s!"{h},{b},{r},{v},{ok},{xs.sum},{ys.sum},{xs.length},{ys.length},{stopped}"

end Experiments.NOFailureStudy
