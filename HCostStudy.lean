import RCompress.Formats.Zstd.Reverse.DeferredRecovery
import RCompress.Algorithms.Waves.FrontierOutputCost

open RCompress LZ Zstd Backward Wave
def main (args : List String) : IO Unit := do
  IO.println "n,case,cap,total,peak,root,root_minimum,all_minimum"
  let endAt := if args.contains "--extended" then 24 else 20
  for n in [15,18,20,21,22,23,24] do
    if n > endAt then continue
    for (v,id) in ([(List.range n).map (fun i => UInt8.ofNat (i%4)),
        (List.range n).map (fun i => UInt8.ofNat ((i*i+i/7)%2))] : List Bytes).zipIdx do
      let q := Search.Wire.fresh ⟨v,17,3,8,16⟩
      let table := Joint.build (Deferred.machine q).tariff q.task.work.restricted 8 16 n
      let lens := table.toList.map List.length
      let root := lens.getLast?.getD 0
      let minWork (k : Nat) := k*(k-1)
      IO.println s!"{n},{id},16,{lens.sum},{lens.max?.getD 0},{root},{minWork root},{(lens.map minWork).sum}"
      (← IO.getStdout).flush
