import RCompress.Algorithms.Reservation.StreamForecast
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Shared.Stream

namespace Experiments.OBFoldStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "n,blocks,policies,exits,trials,matched,maxGrowth,minGrowth"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [1,3,31,127,511,1009,4096] do
    for countBlocks in [1,3,8] do
      let window : Window := ⟨10,false⟩
      let part := fun i =>
        let data := List.replicate n (UInt8.ofNat (i+31))
        let head := if i == 0 then window.wire else []
        Wire.pack (head ++ rawBlock head.length data)
      let parts := (List.range countBlocks).map part ++ [Wire.pack stop]
      let k := n*countBlocks
      let base := Growth.Study.log ⟨.powers,k⟩ std.context src false parts
      let mut trials := 0
      let mut hits := 0
      let mut worst := 0
      let mut best := countBlocks
      for pol in [Strategy.terminal,.minimax,.powers] do
        let target : Settings := ⟨pol,k⟩
        let logRows := Growth.Study.log target std.context src false parts
        unless Growth.count target std.context src false parts == some k do
          throw <| IO.userError "raw stream"
        let quoted := Growth.Study.forecast target base
        unless aggregate logRows == quoted do throw <| IO.userError "sum"
        worst := max worst quoted.grew
        best := min best quoted.grew
        for i in [0:parts.length+1] do
          let a := aggregate (logRows.take i)
          let b := aggregate (logRows.drop i)
          unless a.add b == quoted do throw <| IO.userError "boundary"
          trials := trials+1
          hits := hits+1
      IO.println s!"{n},{countBlocks},3,{parts.length},{trials},{hits},{worst},{best}"

end Experiments.OBFoldStudy
