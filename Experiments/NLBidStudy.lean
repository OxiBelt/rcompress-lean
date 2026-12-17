import RCompress.Algorithms.Reservation.Reservation

namespace Experiments.NLBidStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "alphabet,quadruples,valid,largestSum,largestFinal"
  for n in [1,2,3,4,5,6,7,8,12,16] do
    let mut legal := 0
    let mut cost := 0
    let mut last := 0
    for a in [0:n] do
      for b in [0:n] do
        for c in [0:n] do
          for d in [0:n] do
            let plan := [d,c,b,a]
            let ok := arranged plan
            unless ok == decide (0 < a ∧ a < b ∧ b < c ∧ c < d) do
              throw <| IO.userError "ordering"
            if ok then
              legal := legal+1
              cost := max cost plan.sum
              last := max last (Reservation.top plan)
    IO.println s!"{n},{n^4},{legal},{cost},{last}"

end Experiments.NLBidStudy
