import RCompress.Algorithms.Reservation.ReservationCases

namespace Experiments.NLParetoStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "ceiling,denominator,held,overlap,traffic,tiedPlans,minimumTotal"
  for v in [0:13] do
    let plans := schedules v
    for d in [1,2,4,8,16] do
      let front := (Reservation.frontier d v).eraseDups
      let labels := plans.map (fun xs => (xs,need d v xs))
      for b in front do
        let ties := labels.filter (fun entry => entry.2 == b)
        let some cheap := (ties.map (fun z => z.1.sum)).min?
          | throw <| IO.userError "unattainable"
        unless efficient d v b do throw <| IO.userError "dominated"
        IO.println s!"{v},{d},{b.held},{b.peak},{b.writes},{ties.length},{cheap}"

end Experiments.NLParetoStudy
