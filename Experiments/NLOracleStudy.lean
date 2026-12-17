import RCompress.Algorithms.Reservation.OracleMinimum

namespace Experiments.NLOracleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "held,peak,writes,denominator,limit,explored,valid,minimum,ascending"
  for (h,p,r) in [(4,8,12),(6,10,12),(6,10,16),(8,12,13),(8,12,15),(8,12,16),(16,20,24)] do
    let budget := ratio h p r 4 (by decide)
    for n in [0:14] do
      let possible := Reservation.candidates budget n
      let reference := Reservation.oracle budget n
      let localPlans := (schedules n).filter (accepts budget)
      unless possible == localPlans && reference.isSome == !possible.isEmpty do
        throw <| IO.userError "admitted schedules"
      if let some best := reference then
        unless possible.contains best && possible.all (fun y => best.sum ≤ y.sum) do
          throw <| IO.userError "optimal oracle"
      let price := reference.map (fun xs => toString xs.sum) |>.getD "none"
      let path := reference.map (fun xs => String.intercalate "-" (xs.reverse.map toString)) |>.getD "none"
      IO.println s!"{h},{p},{r},4,{n},{(schedules n).length},{possible.length},{price},{path}"

end Experiments.NLOracleStudy
