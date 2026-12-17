import RCompress.Formats.Brotli.Snapshots.Order.TwinLookup

namespace Experiments.MRCoverStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "length,periods,pages,oneLoad,twoLoads,singleMisses"
  for n in [0,1,7,8,9,24,25,65,129,260,511,1024] do
    let xs := (List.range n).map fun i => ((i/11+i%3)*71)%15
    let mut scale := 1
    let mut one := 0
    let mut two := 0
    let mut misses := 0
    for u in [1:Ranges.groups xs+3] do
      if u == 2*scale then scale := scale*2
      unless scale == 2^u.log2 do throw <| IO.userError "scale"
      let read := fun j : Nat => Ranges.span xs j scale
      for i in [:Page.amount (8*u) n] do
        let required := key (Page.chunk xs.toArray (8*u) i)
        let got := Ranges.twin read scale u (u*i)
        unless got == required do throw <| IO.userError "pair"
        if u == scale then one := one+1 else two := two+1
        if read (u*i) != required then misses := misses+1
    IO.println s!"{n},{Ranges.groups xs+2},{one+two},{one},{two},{misses}"

end Experiments.MRCoverStudy
