import RCompress.Algorithms.Reservation.RoundedGrowth

namespace Experiments.NMNextStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "numerator,denominator,demands,nonintegral,unitIncrements,largestSlack"
  for d in [1,2,3,4,5,7,16,31] do
    for a in [d+1:2*d+1] do
      let mut nonintegral := 0
      let mut singles := 0
      let mut gap := 0
      for x in [0:4097] do
        let y := target a d x
        unless x < y && a*x ≤ y*d && y*d ≤ a*(x+1) && (x+y)*d ≤ (a+d)*(x+1) do
          throw <| IO.userError "rounding"
        let unspent := a*(x+1)-y*d
        if unspent != 0 then nonintegral := nonintegral+1
        if x+1 == y then singles := singles+1
        gap := max gap unspent
      IO.println s!"{a},{d},4097,{nonintegral},{singles},{gap}"

end Experiments.NMNextStudy
