import RCompress.Algorithms.Reservation.PendingCharge
import RCompress.Experiments.Interrupt
import RCompress.Spec.EchoCut

namespace Experiments.OBAdvanceStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "fixture,limit,tests,advanced,paused,agreed"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let project := fun (next : Rolling.Next) =>
    match next with
    | .more u r => (true,u.stored,u.demand,u.rank,r)
    | .pause u r => (false,u.stored,u.demand,u.rank,r)
  let prior := Echo.begin ⟨10,false⟩ (List.replicate 67 119)
  for (name,wire) in [("literal",Experiments.Interrupt.five),("copy",prior++Echo.again 67)] do
    for k in [0,4,5,67,133,134,2048] do
      let mut n := 0
      let mut pass := 0
      for i in [0:wire.length+1] do
        for pol in policies do
          let f := ((Growth.begin ⟨pol,k⟩ std.context src false).feed (wire.take i)).drain
          let bs := f.suffix ++ Wire.unpack (wire.drop i)
          let fast := Rolling.advance k f.state bs
          unless project fast == project (Rolling.baseline k f.state bs) do
            throw <| IO.userError "advance"
          if let .more .. := fast then pass := pass+1
          n := n+1
      IO.println s!"{name},{k},{n},{pass},{n-pass},{n}"

end Experiments.OBAdvanceStudy
