import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.LayoutPrices
import RCompress.Formats.Brotli.Snapshots.FullFootprint
import RCompress.Formats.Brotli.Snapshots.PooledExecution

namespace Experiments.MKSharedStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let file := Masks.Repeated.file
  let raw := file.put
  let d := Search.Length.Saturated.dict s
  IO.println "method,active,tax,checks,bytes,accepted,shortBudget"
  for (method,j) in Palette.forms.zipIdx do
    let f := Palette.guarded .compact 16 (fun _ => method)
    for (live,tax) in [(false,0),(true,0),(true,16320)] do
      let plan := Masks.Inspect.dispatch (fun i _ => if live then (i+1)%17 else 0) tax
      let some obj := Palette.Pool.readFile f plan s false raw | throw <| IO.userError "read"
      unless (Palette.Pool.readFile f plan s false raw.dropLast).isNone do
        throw <| IO.userError "file extent"
      let mut count := 0
      let mut bytes := 0
      for i in [:64] do
        let n := 4+(i%21)
        let pop := population d.words.depths n
        for a in [0,15,16,pop-1] do
          let offset := i*3*pop+a
          let some x := d.get n offset | throw <| IO.userError "rank"
          let stream := Brotli.Singleton.encode file n (i*d.capacity n+offset) x.length
          unless obj.inflate s.context true x.length stream == some x &&
              Shared.inflate s file x.length stream == some x &&
              (obj.inflate s.context true (x.length-1) stream).isNone do
            throw <| IO.userError "stream"
          count := count+1
          bytes := bytes+stream.length
      IO.println s!"{j},{live},{tax},{count*2},{bytes},{count},{count}"

end Experiments.MKSharedStudy
