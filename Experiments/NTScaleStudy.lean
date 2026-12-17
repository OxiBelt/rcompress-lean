import RCompress.Algorithms.Reservation.PhysicalReach

namespace Experiments.NTScaleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "d,h,p,capacities,unitSteps,larger,largestStep,limit,peakTighter"
  for d in [1,2,3,5,7,16,128] do
    for (h,b) in [(d,2*d),(d+1,2*d+1),(2*d,3*d),(3*d,3*d),(5*d,5*d+1)] do
      let mut one := 0
      let mut large := 0
      let mut peak := 0
      for x in [0:65536] do
        let y := Levels.capacity h b d x
        let next := Levels.capacity h b d (x+1)
        unless x < y && y < next && Inverse.parent h b d y == x &&
            Inverse.parent h b d (y+1) == x+1 do throw <| IO.userError "edge"
        if y < h*(x+1)/d then peak := peak+1
        if next == y+1 then one := one+1
        large := max large (next-y)
      IO.println s!"{d},{h},{b},65536,{one},{65536-one},{large},{Levels.capacity h b d 65535},{peak}"

end Experiments.NTScaleStudy
