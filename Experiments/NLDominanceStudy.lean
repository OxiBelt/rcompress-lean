import RCompress.Algorithms.Reservation.EarliestExtension

namespace Experiments.NLDominanceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "hold,overlap,writes,target,candidates,minimum,predecessor,earliest,ties"
  for (h,m,r) in [(1,2,5),(2,2,4),(2,3,3),(2,3,4),(2,3,7),(3,4,8)] do
    let p := fixed h m r
    for n in [1:15] do
      let mut options := 0
      let mut low := n*n+1
      let mut previous := 0
      let mut earliest := n
      let mut ties := 0
      for mask in [0:2^(n-1)] do
        let rest := ((List.range' 1 (n-1)).filter fun i => mask.testBit (i-1)).reverse
        let plan := n::rest
        if accepts p plan then
          options := options+1
          earliest := min earliest (top rest)
          if plan.sum < low then
            low := plan.sum
            previous := top rest
            ties := 1
          else if plan.sum == low then ties := ties+1
      if options != 0 then
        unless ties == 1 && previous == earliest do throw <| IO.userError "minimum predecessor"
      let best := if options == 0 then "none" else toString low
      let chosen := if options == 0 then "none" else toString previous
      let first := if options == 0 then "none" else toString earliest
      IO.println s!"{h},{m},{r},{n},{options},{best},{chosen},{first},{ties}"

end Experiments.NLDominanceStudy
