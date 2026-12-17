import RCompress.Algorithms.Reservation.DemandPrices

namespace Experiments.NLSemStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "shape,demand,held,peak,writes,events"
  for (label,order) in [("unit",List.range' 1 32),("double",[1,2,4,8,16,32]),
      ("eager",[32]),("irregular",[2,3,7,11,19,31,32])] do
    for n in [0:33] do
      let mut held := 0
      let mut peak := 0
      let mut work := 0
      let mut events := 0
      for slot in order do
        if n ≤ held then break
        peak := held+slot
        held := slot
        work := work+slot
        events := events+1
      let b := atDemand n order.reverse
      unless b == Bill.mk held peak work && n ≤ held && peak ≤ work do
        throw <| IO.userError "forward allocation simulation"
      IO.println s!"{label},{n},{held},{peak},{work},{events}"

end Experiments.NLSemStudy
