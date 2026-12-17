import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle

namespace Experiments.MMEvalStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,case,orders,cells,moves,score,differentWinner"
  for n in [:9] do
    let xs := alternatives n
    for c in [0,1,2,3,4,5] do
      let gain := fun m : Nat =>
        if c == 0 then 0 else (m*c*53+(m%31)^2+17)%257
      let ref := exhaustive n gain
      let r := OrderDP.packed.optimize n gain
      unless xs.contains r.rev.reverse && r.total == objective gain ref &&
          r.total == objective gain r.rev.reverse do throw <| IO.userError "oracle"
      IO.println s!"{n},{c},{xs.length},{2^n},{n*2^n/2},{r.total},{ref != r.rev.reverse}"

end Experiments.MMEvalStudy
