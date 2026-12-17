import RCompress.Formats.Brotli.Snapshots.Order.ActiveRewards

namespace Experiments.MNMasksStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "alphabet,pages,masks,active,avoided,compared,maxReward"
  for n in [:17] do
    let ps := (List.range 31).map (fun i => OrderDP.members n ((i*i*19+i+3)%2^n))
    let s := summarize n ps
    let mut touched := 0
    let mut verified := 0
    let mut peak := 0
    for m in [:2^n] do
      let val := s.gain m
      let yes := active n m
      if yes then touched := touched+1
      if n ≤ 10 || m%211 == 0 then
        unless val == reward n ps m do throw <| IO.userError "reward"
        verified := verified+1
      unless val ≤ ps.length && (yes || val == 0) do throw <| IO.userError "cap"
      peak := max peak val
    IO.println s!"{n},{ps.length},{2^n},{touched},{(2^n-touched)*ps.length},{verified},{peak}"

end Experiments.MNMasksStudy
