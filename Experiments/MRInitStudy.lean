import RCompress.Formats.Brotli.Snapshots.Order.GroupMasks

namespace Experiments.MRInitStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "labels,length,slots,wordBytes,reads,byteMisses,wordMisses"
  for k in [1,7,8,9,15,16,17] do
    for n in [0,1,7,8,9,63,129,513,32767,32768,32769] do
      let xs := (List.range n).map fun i => (i+3)%k
      let a := Ranges.seed Zeta.natural xs
      let b := Ranges.seed Zeta.byte xs
      let c := Ranges.seed Zeta.word xs
      let x := xs.toArray
      let mut u := 0
      let mut w := 0
      for j in [:a.size+2] do
        let y := key (Page.chunk x 8 j)
        unless Zeta.natural.read a j == y do throw <| IO.userError "seed"
        if Zeta.byte.read b j != y then u := u+1
        if Zeta.word.read c j != y then w := w+1
      unless a.size == (n+7)/8 && (k > 8 || u == 0) && (k > 16 || w == 0) do
        throw <| IO.userError "word bounds"
      IO.println s!"{k},{n},{a.size},{2*c.size},{a.size+2},{u},{w}"

end Experiments.MRInitStudy
