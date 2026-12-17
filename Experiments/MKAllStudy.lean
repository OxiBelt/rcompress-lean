import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Brotli.Snapshots.DataCensus

namespace Experiments.MKAllStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli.Snapshots.Palette.Pool

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let file := Masks.Repeated.file
  let l := Masks.Repeated.lib s
  let bs := file.tables.map.pairs
  let d := Search.Length.Saturated.dict s
  IO.println "layout,charge,payload,length,population,maskHits,rankChecks,streams"
  for (m,j) in [Tile.Layout.flat,.compact].zipIdx do
    for tax in [0,16320] do
      let plan := Masks.Inspect.dispatch Masks.Repeated.quota tax
      let p := deployment s m tax
      let bytes := Palette.Pool.cost p
      let entries := (bs.map (Palette.Pool.bindSource l p)).toArray
      let some decoder := Palette.Pool.readFile (Palette.Pool.palette m) plan s false file.put
        | throw <| IO.userError "file"
      unless bytes == 5275 && entries.size == 64 do throw <| IO.userError "storage"
      for n in [4:25] do
        let pop := population d.words.depths n
        let mut tested := 0
        for i in [:pop] do
          let key := i%64
          let some src := entries[key]? | throw <| IO.userError "binding"
          let x := d.words.fetch n i
          let localID := ((i+7*n)%255)*pop+i
          unless Palette.resolve src.rows n i n == some (Palette.image x) &&
              Palette.fetch src n localID == d.get n localID do throw <| IO.userError "rank"
          if i < 64 || i == pop-1 then
            let some out := d.get n localID | throw <| IO.userError "word"
            let wire := Brotli.Singleton.encode file n (key*d.capacity n+localID) out.length
            unless decoder.inflate s.context true out.length wire == some out do
              throw <| IO.userError "stream"
            tested := tested+1
        IO.println s!"{j},{tax},{bytes},{n},{pop},{pop},{pop},{tested}"

end Experiments.MKAllStudy
