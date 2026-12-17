import RCompress.Formats.Brotli.Snapshots.Order.PrefixVolume

namespace Experiments.MNLevelStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "alphabet,bits,orders,marks,tested,covered"
  for n in [0,1,2,3,4,5,7,8,9,12,15,16] do
    let b := Snapshots.bits n
    let base := List.range n
    let mut marks := 0
    let mut attempts := 0
    let mut ok := 0
    for i in [:n+1] do
      let order := base.drop i ++ base.take i
      for j in [:n] do
        unless cardinal n (key (order.take (j+1))) == j+1 do throw <| IO.userError "size"
      for d in [:b] do
        let chosen := key (order.take (2^d))
        unless cardinal n chosen == 2^d && 2^d < n do throw <| IO.userError "mark"
        marks := marks+1
        for seed in [:257] do
          let page := OrderDP.members n ((seed*271+7)%2^n)
          let hit := Pages.contains (key page) chosen
          unless hit == (Pages.width order page ≤ d) do throw <| IO.userError "coverage"
          attempts := attempts+1
          if hit then ok := ok+1
    IO.println s!"{n},{b},{n+1},{marks},{attempts},{ok}"

end Experiments.MNLevelStudy
