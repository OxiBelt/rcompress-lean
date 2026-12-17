import RCompress.Algorithms.Reservation.ClipPaths

namespace Experiments.NLClipStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "limit,feasible,subtargets,unchangedGap,additionalSavings,largestExtra"
  let p := fixed 2 3 4
  for n in [1:15] do
    let mut valid := 0
    let mut trials := 0
    let mut tight := 0
    let mut gain := 0
    let mut peak := 0
    for mask in [0:2^(n-1)] do
      let plan := n::((List.range' 1 (n-1)).filter fun i => mask.testBit (i-1)).reverse
      if accepts p plan then
        valid := valid+1
        for q in [0:n+1] do
          let smaller := Reservation.clip q plan
          unless top smaller == q && accepts p smaller && smaller.sum+(n-q) ≤ plan.sum do
            throw <| IO.userError "prefix"
          let diff := plan.sum-(smaller.sum+(n-q))
          if diff == 0 then tight := tight+1
          gain := gain+diff
          peak := max peak diff
          trials := trials+1
    IO.println s!"{n},{valid},{trials},{tight},{gain},{peak}"

end Experiments.NLClipStudy
