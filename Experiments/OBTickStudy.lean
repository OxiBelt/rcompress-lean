import RCompress.Algorithms.Reservation.BoundaryPrediction
import RCompress.Spec.EchoCut

namespace Experiments.OBTickStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "n,limit,trials,predicted,liveTransfers,closed,differentCosts"
  let some std := standard | throw <| IO.userError "standard"
  for n in [2,7,31,257,511,1008,2032] do
    let stream := Echo.begin ⟨11,false⟩ (List.replicate n 120)
    let tail := Echo.again n
    for k in [n-1,n,n+n,65536] do
      let mut checks := 0
      let mut matchesCount := 0
      let mut active := 0
      let mut final := 0
      let mut different := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        let q : Settings := ⟨pol,k⟩
        let mut base := Growth.begin ⟨.powers,k⟩ std.context (ordinary std) false
        let mut alt := Growth.begin q std.context (ordinary std) false
        for chunk in [[],stream.take 1,stream.drop 1,tail.take 2,[],tail.drop 2,[0]] do
          let a := base.feed chunk
          let b := alt.feed chunk
          base := a.drain
          alt := b.drain
          let counter := actual b.state alt.state
          unless predict q (observed a) == counter do throw <| IO.userError "quote"
          matchesCount := matchesCount+1
          if actual a.state base.state != counter then different := different+1
          if let .live _ := (observed a).phase then active := active+1
          if (observed a).phase == .closed then
            unless counter == Growth.Study.zero do throw <| IO.userError "final"
            final := final+1
          checks := checks+1
      IO.println s!"{n},{k},{checks},{matchesCount},{active},{final},{different}"

end Experiments.OBTickStudy
