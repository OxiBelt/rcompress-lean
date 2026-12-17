import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.OnlineGrowth

namespace Experiments.NTGreedyStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "h,p,r,limits,greedyMatches,solutionMatchesBinary,solverMatches,firstDifference"
  for (h,b,r) in [(2,3,4),(2,4,4),(2,3,5),(3,3,4),(3,4,4),(4,6,3)] do
    let p := fixed h b r
    let mut good := 0
    let mut ties := 0
    let mut optimized := 0
    let mut firstMiss := 0
    for v in [1:513] do
      let xs := Levels.policy Levels.twice v
      let g := greedy p v
      if g == some xs then good := good+1
      let exact := Regret.solve p v
      if g == exact then optimized := optimized+1
      else if firstMiss == 0 then firstMiss := v
      if exact == some xs then ties := ties+1
      if h == 2 then
        unless g == some xs && exact == some xs do throw <| IO.userError "contract"
    IO.println s!"{h},{b},{r},512,{good},{ties},{optimized},{firstMiss}"

end Experiments.NTGreedyStudy
