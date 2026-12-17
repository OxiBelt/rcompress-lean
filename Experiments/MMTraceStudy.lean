import RCompress.Formats.Brotli.Snapshots.Order.WitnessOrder

namespace Experiments.MMTraceStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,pattern,rows,backtracked,shortFuelTruncates"
  for n in [:15] do
    for param in [0,1,5] do
      let gain := fun x : Nat => (x*param+x/16*param)%31
      let a := OrderDP.fill n gain (2^n)
      let pointers := a.map fun cell => cell.rev.headD 0
      let next := fun m : Nat => pointers[m]?.getD 0
      let mut length := 0
      let mut short := 0
      for (row,m) in a.zipIdx do
        let path := backtrack next n m
        unless path == row.rev do throw <| IO.userError "trace"
        length := length+path.length
        if !path.isEmpty && backtrack next (path.length-1) m != row.rev then short := short+1
      IO.println s!"{n},{param},{a.size},{length},{short}"

end Experiments.MMTraceStudy
