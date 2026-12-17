import RCompress.Algorithms.Reservation.RepriceTrace
import RCompress.Spec.EchoCut

namespace Experiments.OBSameStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "prior,cases,wireDecodes,projections,different,identical"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let policies := [Strategy.terminal,.minimax,.powers]
  for n in [2,3,7,15,31,127,257,511,1008,4096] do
    let prior := Echo.begin ⟨16,false⟩ (List.replicate n 90)
    let last := Echo.again n
    let mut casesCount := 0
    let mut count := 0
    let mut diffs := 0
    for k in [n-1,n,n+n-1,n+n,65536] do
      for parts in [[prior++last],[prior,last],[prior,[],last.take 2,last.drop 2],[prior,last,[0]]] do
        let runs := policies.map fun p => (p,Growth.Study.log ⟨p,k⟩ std.context src false parts)
        for (_,xs) in runs do
          for (p,ref) in runs do
            let quote := applyPolicy ⟨p,k⟩ xs
            unless quote == ref do throw <| IO.userError "projection"
            if quote != xs then diffs := diffs+1
            count := count+1
        casesCount := casesCount+1
    IO.println s!"{n},{casesCount},{3*casesCount},{count},{diffs},{count-diffs}"

end Experiments.OBSameStudy
