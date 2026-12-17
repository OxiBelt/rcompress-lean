import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.CompiledRewards

namespace Experiments.MNRewardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,pages,cells,possibleMoves,upperWidth,selected,reduction,accepted"
  for n in [:18] do
    for count in [0,1,8,32,64] do
      let ps := (List.range count).map fun i =>
        let ids := (13*i*i+7*i+5)%2^n
        let a := members n ids
        a++a.reverse
      let high := count*Snapshots.bits n
      match Pages.synthesize n ps with
      | none =>
        unless n > 16 do throw <| IO.userError "refusal"
        IO.println s!"{n},{count},0,0,{high},0,0,false"
      | some c =>
        let w := Pages.sumWidth ps c.rev.reverse
        unless w+c.total == high && c.rev.mergeSort == List.range n do
          throw <| IO.userError "optimum"
        if n ≤ 7 then
          let prices := (alternatives n).map (Pages.sumWidth ps)
          unless prices.foldl min high == w do throw <| IO.userError "oracle"
        IO.println s!"{n},{count},{2^n},{n*2^n/2},{high},{w},{c.total},true"

end Experiments.MNRewardStudy
