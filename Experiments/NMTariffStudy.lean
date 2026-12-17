import RCompress.Algorithms.Reservation.TrafficThreshold
import RCompress.Algorithms.Reservation.RationalPrices

namespace Experiments.NMTariffStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "originalDenominator,held,transient,effective,numerator,denominator,coarseRate,roundedExcess"
  for d in [1,2,3,4,5,7,8,16,31,32,64] do
    for a in [d+1:2*d+1] do
      let m := a-d
      for (h,p) in [(a,3*d),(2*d,a+d),(a,a+d)] do
        let best := a*a
        let some raw := Joint.threshold h p d | throw <| IO.userError "no bound"
        let some fine := Joint.threshold (h*m) (p*m) (d*m)
          | throw <| IO.userError "grid"
        unless best == fine && raw*m ≥ fine && raw*m < fine+m do
          throw <| IO.userError "rational minimum"
        IO.println s!"{d},{h},{p},{a},{best},{d*m},{raw},{raw*m-fine}"

end Experiments.NMTariffStudy
