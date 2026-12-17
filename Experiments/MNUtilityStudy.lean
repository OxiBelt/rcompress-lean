import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSavings

namespace Experiments.MNUtilityStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,orders,proposals,thresholds,maskPairs,hit"
  for n in [:17] do
    let base := List.range n
    let mut tests := 0
    let mut hits := 0
    for shift in [:n+1] do
      let order := base.drop shift ++ base.take shift
      for seed in [:256] do
        let xs := members n ((seed*197+31)%2^n)
        let r := utility n (key xs)
        unless objective r order + Pages.width order xs == Snapshots.bits n do
          throw <| IO.userError "width balance"
        for i in [:n+1] do
          let m := key (order.take i)
          let expected := (active n m && Pages.contains (key xs) m).toNat
          unless r m == expected do throw <| IO.userError "activation"
          tests := tests+1
          hits := hits+expected
    IO.println s!"{n},{n+1},{256*(n+1)},{Snapshots.bits n},{tests},{hits}"

end Experiments.MNUtilityStudy
