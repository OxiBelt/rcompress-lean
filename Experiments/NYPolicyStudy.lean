import RCompress.Algorithms.Reservation.HistoryStrategies

namespace Experiments.NYPolicyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "window,kind,events,bound,held,peak,writes"
  for w in [0,1,2,7,15,31,127,256,512,2048,32768,131072,2^23,2^24-16,2^62-16] do
    for strategy in [Strategy.terminal,.minimax,.powers] do
      let xs := strategy.plan w
      unless xs.length ≤ w.log2+2 && top xs == w && accepts (fixed 2 3 4) xs do
        throw <| IO.userError "strategy"
      let bill := atDemand w xs
      IO.println s!"{w},{repr strategy},{xs.length},{w.log2+2},{bill.held},{bill.peak},{bill.writes}"

end Experiments.NYPolicyStudy
