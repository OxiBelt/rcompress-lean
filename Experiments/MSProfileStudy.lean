import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.SummaryFrontiers

namespace Experiments.MSProfileStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "length,positions,symbols,cap,cache,payload,setupReads,updates,queries,logicalReads,writes,charged,raw,optimizerCalls,bytes"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch s.dict.words 2048 n)
    let base := vs.eraseDups
    let result := Ranges.select defaultPolicy base vs
    let layout := emit base vs result.state.best
    let len := vs.length
    let r := rollingCost len
    let a := plainCost len
    let t := Ranges.taps len (Tail.periods len)
    let q := Ranges.requests len
    let stages := result.doubles
    let updates := stages*result.table.masks.size
    unless q == 2*Ranges.pairs (Ranges.budget len) (Ranges.budget len) &&
        r.reads == 2*updates+q && r.writes == result.table.masks.size+updates &&
        r.traffic < a.traffic do throw <| IO.userError "standard charges"
    for cap in [0,32,64,128,256,512] do
      let b := Ranges.selected cap len
      let mode := useTable cap len
      unless b.storage ≤ cap && (mode || cap < r.storage) do throw <| IO.userError "peak"
      IO.println s!"{n},{len},{base.length},{cap},{mode},{b.storage},{b.ordinals},{if mode then updates else 0},{t},{b.reads},{b.writes},{b.traffic},{a.traffic},{result.state.cost.calls},{layout.bytes}"

end Experiments.MSProfileStudy
