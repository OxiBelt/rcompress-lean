import RCompress.Algorithms.Reservation.PriceConstraints

namespace Experiments.NLScaleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "denominator,hold,peak,traffic,comparisons,accepted"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      for a in [d,3*d/2,2*d] do
        for b in [2*d,3*d] do
          for c in [2*d,3*d,4*d] do
            let p := ratio a b c d pos
            let mut count := 0
            let mut accepted := 0
            for n in [0:129] do
              for w in [0,n/2,n,n+1,2*n-1,3*n,4*n] do
                let q : Bill := ⟨w,w+n/2,w+n⟩
                let expected := decide (w*d ≤ a*n ∧ (w+n/2)*d ≤ b*n ∧ (w+n)*d ≤ c*n)
                unless decide (q.within (p.cap n)) == expected do throw <| IO.userError "price"
                if expected then accepted := accepted+1
                count := count+1
            IO.println s!"{d},{a},{b},{c},{count},{accepted}"

end Experiments.NLScaleStudy
