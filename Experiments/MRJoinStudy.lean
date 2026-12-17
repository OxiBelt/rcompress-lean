import RCompress.Formats.Brotli.Snapshots.Order.OverlapKeys

namespace Experiments.MRJoinStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "length,words,pairs,overlaps,truncated,xorFails,additionFails"
  for n in [:11] do
    let mut count := 0
    let mut over := 0
    let mut cut := 0
    let mut badX := 0
    let mut badA := 0
    for word in [:2^n] do
      let xs := (List.range n).map fun i => if word.testBit i then 1 else 0
      for k in [:n+2] do
        for shift in [:k+1] do
          let left := key (xs.take k)
          let right := key ((xs.drop shift).take k)
          let truth := key (xs.take (shift+k))
          unless (left ||| right) == truth do throw <| IO.userError "union"
          if shift < min n k then over := over+1
          if shift+k > n then cut := cut+1
          if (left ^^^ right) != truth then badX := badX+1
          if left+right != truth then badA := badA+1
          count := count+1
    IO.println s!"{n},{2^n},{count},{over},{cut},{badX},{badA}"

end Experiments.MRJoinStudy
