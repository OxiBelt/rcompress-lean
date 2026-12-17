import RCompress.Formats.Brotli.Snapshots.Order.ScoresOnly

namespace Experiments.MMDirectStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,seed,positions,traceSteps,matches,score"
  for n in [:16] do
    for seed in [0,1,7] do
      let gain := fun x : Nat => (x*seed*19+seed*(x/11))%59
      let a := direct.tabulate n gain (2^n)
      let b := OrderDP.fill n gain (2^n)
      let mut ok := 0
      for (r,i) in b.zipIdx do
        unless direct.lookup a i == link r do throw <| IO.userError "cell"
        ok := ok+1
      let target := direct.recover n a
      unless target == OrderDP.read b (2^n-1) && target == direct.optimize n gain do
        throw <| IO.userError "recovery"
      IO.println s!"{n},{seed},{a.size},{n},{ok},{target.total}"

end Experiments.MMDirectStudy
