import RCompress.Algorithms.Reservation.UnitSchedules

namespace Experiments.NLUnitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "ceiling,resizes,writes,minimumRatio,checkedNeighborBudgets"
  for n in [0,1,2,3,4,5,6,7,8,16,31,32,64,128,256,1024,4096,32768] do
    let plan := tight n
    let r := if n == 0 then 0 else (n+2)/2
    unless plan.length == n && 2*plan.sum == n*(n+1) do throw <| IO.userError "triangular"
    if n ≤ 1024 then
      unless accepts (fixed 1 2 r) plan &&
          (n == 0 || !(accepts (fixed 1 2 (r-1)) plan)) do throw <| IO.userError "ratio"
    IO.println s!"{n},{plan.length},{plan.sum},{r},{decide (n ≤ 1024)}"

end Experiments.NLUnitStudy
