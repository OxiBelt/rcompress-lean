import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.SingleThreshold

namespace Experiments.MNHitStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "labels,level,rank,orders,pages,covered,uncovered"
  for n in [2:7] do
    let all := OrderDP.alternatives n
    for d in [:Snapshots.bits n] do
      let mut hit := 0
      let mut miss := 0
      for order in all do
        for m in [:2^n] do
          let vs := OrderDP.members n m
          let value := objective (Pages.one n m d) order
          let expect := decide (Pages.width order vs ≤ d)
          unless value == expect.toNat do throw <| IO.userError "threshold"
          if expect then hit := hit+1 else miss := miss+1
      unless hit == all.length * 2^(2^d) do throw <| IO.userError "coverage count"
      IO.println s!"{n},{d},{2^d},{all.length},{2^n},{hit},{miss}"

end Experiments.MNHitStudy
