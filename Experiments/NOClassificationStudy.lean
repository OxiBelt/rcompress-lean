import RCompress.Algorithms.Reservation.UniversalInversion

namespace Experiments.NOClassificationStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "unit,memoryPairs,uniformAtFour,inverseAtFour,requiresChecks,additionalNumeratorMax,tooTight"
  for d in [1,2,3,4,7,16,32,64,128] do
    let mut n := 0
    let mut count := 0
    let mut direct := 0
    let mut gap := 0
    let mut no := 0
    for h in [d:5*d+1] do
      for b in [2*d:6*d+1] do
        n := n+1
        let a := Inverse.factor h b d
        let uniform := decide (Joint.Feasible h b (4*d) d)
        let fast := decide (Inverse.Safe h b (4*d) d)
        unless uniform == decide (2*d ≤ a) && fast == (2*d == a) do
          throw <| IO.userError "at four"
        if a ≤ d then no := no+1
        if fast then direct := direct+1
        if uniform then
          count := count+1
          let price := (a*a+(a-d)-1)/(a-d)
          unless decide (Safe h b price d) && !(decide (Safe h b (price-1) d)) do
            throw <| IO.userError "tariff"
          gap := max gap (price-4*d)
    IO.println s!"{d},{n},{count},{direct},{count-direct},{gap},{no}"

end Experiments.NOClassificationStudy
