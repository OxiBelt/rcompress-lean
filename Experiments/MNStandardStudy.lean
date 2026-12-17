import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.CompleteRows

namespace Experiments.MNStandardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,symbols,period,solves,cells,minimum,menu,saved,checks"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let base := vs.eraseDups
    unless base.length ≤ 16 && vs.length ≤ 2048 &&
        vs.length == 2^(vs.length.log2) do throw <| IO.userError "envelope"
    let old := Page.Ends.outcome vs base Page.Ends.units
    let best := Pages.standard base vs
    let solves := (Page.Ends.units.filter (fun u => 8*u < vs.length)).length
    unless best.2.bytes ≤ old.bytes do throw <| IO.userError "minimum"
    for (v,i) in vs.zipIdx do
      unless best.2.lookup i == some v do throw <| IO.userError "value"
    unless (best.2.lookup vs.length).isNone do throw <| IO.userError "limit"
    IO.println s!"{n},{vs.length},{base.length},{8*best.1},{solves},{solves*2^base.length},{best.2.bytes},{old.bytes},{old.bytes-best.2.bytes},{vs.length+1}"

end Experiments.MNStandardStudy
