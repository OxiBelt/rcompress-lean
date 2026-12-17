import RCompress.Algorithms.Waves.ProbePermute
import RCompress.Formats.Brotli.Snapshots.Order.SubsetOrders

namespace Experiments.MMGridStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.LZ.Wave.Joint.Probe.Normal

def run : IO Unit := do
  IO.println "labels,price,cells,oracleOrders,objective,matches"
  for n in [:9] do
    for seed in [0,1,3,11] do
      let gain := fun x : Nat => (x*x*seed+x%17*3+5)%41
      let a := OrderDP.fill n gain (2^n)
      let mut count := 0
      let mut tied := 0
      for m in [:2^n] do
        let xs := OrderDP.members n m
        let candidates := enumerate xs.length xs
        let charges := candidates.map (OrderDP.objective gain)
        let r := OrderDP.read a m
        unless candidates.contains r.rev.reverse && r.total == charges.foldl max 0 &&
            OrderDP.objective gain r.rev.reverse == r.total do throw <| IO.userError "cell"
        count := count+candidates.length
        tied := tied+charges.count r.total
      unless a.size == 2^n && OrderDP.read a (2^n-1) == solution n gain do
        throw <| IO.userError "grid"
      IO.println s!"{n},{seed},{a.size},{count},{(solution n gain).total},{tied}"

end Experiments.MMGridStudy
