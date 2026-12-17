import RCompress.Algorithms.Reservation.CompleteOracle

namespace Experiments.NLTripleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "target,schedules,totalResizes,shortest,longest"
  for n in [0:17] do
    let plans := schedules n
    let mut mass := 0
    let mut short := n
    let mut long := 0
    for xs in plans do
      unless top xs == n && arranged xs && xs.length ≤ n do throw <| IO.userError "schedule"
      mass := mass+xs.length
      short := min short xs.length
      long := max long xs.length
    unless plans.length == 2^(n-1) do throw <| IO.userError "cardinality"
    IO.println s!"{n},{plans.length},{mass},{short},{long}"

end Experiments.NLTripleStudy
