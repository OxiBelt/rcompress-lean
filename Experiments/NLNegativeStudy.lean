import RCompress.Algorithms.Reservation.LargestStep

namespace Experiments.NLNegativeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "hold,peak,work,denominator,ceiling,result,greedy,minimal,greedyPlan,bestPlan"
  let showPlan := fun p : Option (List Nat) =>
    (p.map (fun xs => String.intercalate "-" (xs.reverse.map toString))).getD "none"
  let showCost := fun p : Option (List Nat) => (p.map (fun xs => toString xs.sum)).getD "none"
  for hold in [2,3,4,5,6,8] do
    for peak in [4,5,6,7,8] do
      for work in [4,5,6,7,8,9,10,12] do
        let p := ratio hold peak work 2 (by decide)
        for n in [1:12] do
          let g := Reservation.greedy p n
          let ref := Reservation.oracle p n
          if let some xs := g then
            unless accepts p xs && top xs == n && ref.isSome do throw <| IO.userError "invalid greedy"
          let word := if g == ref then (if g.isSome then "optimal" else "impossible")
            else if g.isNone then "miss" else "more"
          IO.println s!"{hold},{peak},{work},2,{n},{word},{showCost g},{showCost ref},{showPlan g},{showPlan ref}"

end Experiments.NLNegativeStudy
