import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.PageMinimum

namespace Experiments.MQFeeStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "dictionary"
  IO.println "base,length,labels,units,flat,dyadic,lower,rejectFlat,rejectDyadic,remaining,remainingVisits"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch s.dict.words 2048 n)
    let base := vs.eraseDups
    let xs := Palette.ranks base vs
    let k := base.length
    let dyadic := (Pages.standard base vs).2.stream.bytes
    let flat := Page.charge xs
    let us := Tail.periods vs.length
    let mut best := flat
    let mut a := 0
    let mut b := 0
    for u in us do
      let low := Prune.estimate k u (family u xs)
      let actual := Page.Ends.cost u xs
      unless low ≤ actual do throw <| IO.userError "lower bound"
      if flat ≤ low then a := a+1
      if dyadic ≤ low then b := b+1
      best := min best low
    unless a ≤ b && best ≤ dyadic do throw <| IO.userError "monotone"
    IO.println s!"{n},{vs.length},{k},{us.length},{flat},{dyadic},{best},{a},{b},{us.length-b},{(us.length-b)*2^k}"

end Experiments.MQFeeStudy
