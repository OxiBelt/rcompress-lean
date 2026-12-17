import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ReconstructionLoads

namespace Experiments.NRTotalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Wide

def run : IO Unit := do
  IO.println "unit,cases,positive,negative,exhaustive,events,scalarBits,wordLoads,counts"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      let mut n := 0
      let mut hit := 0
      let mut tiny := 0
      let mut events := 0
      let mut reads := 0
      let mut pops := 0
      let mut bits := 0
      for h in [d-1,d,d+1,2*d,3*d,6*d] do
        for a in [2*d-1,2*d,2*d+1,3*d,7*d] do
          for r in [d,2*d,3*d,4*d,5*d,7*d] do
            let p := ratio h a r d pos
            for v in (List.range 10) ++ [31,63,64,127,257,512] do
              n := n+1
              let x := Wide.solve p v
              unless x == solvePacked p v && x == Plan.solve p v do throw <| IO.userError "reference"
              if v ≤ 9 then
                tiny := tiny+1
                unless x == oracle p v do throw <| IO.userError "exhaustive"
              if let .ok m := buildPacked p v then
                let (xs,z) := Wide.restore m
                unless z.loads ≤ m.bits.size && z.counts ≤ m.high/64+xs.length do
                  throw <| IO.userError "operations"
                hit := hit+1
                bits := bits+m.high
                reads := reads+z.loads
                pops := pops+z.counts
                events := events+xs.length
      IO.println s!"{d},{n},{hit},{n-hit},{tiny},{events},{bits},{reads},{pops}"

end Experiments.NRTotalStudy
