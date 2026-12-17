import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointDecoder

namespace Experiments.MLSuiteStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  let file := Shared.Masks.Repeated.file
  let plan := Shared.Masks.Inspect.dispatch Shared.Masks.Repeated.quota 0
  let l := Shared.Masks.Repeated.lib s
  let d := Shared.Search.Length.Saturated.dict s
  IO.println "layout,cap,bytes,legacy,words,checked,ordinary,shift,bad"
  for (m,j) in [Brotli.Segment.Tile.Layout.flat,.compact].zipIdx do
    for k in [0,4,8,16] do
      let f := Ends.encoder m k Ends.units
      let pool := Palette.Pool.allocate f l (plan l file.tables.map.pairs)
      let used := Palette.Pool.cost pool
      let legacy := Palette.Pool.used (Palette.indexed (Page.builder m k Page.pageWidths) w 2048)
      let full := (Palette.Pool.provision f plan s file)
      let raw := Palette.install f 2048 (Brotli.ordinary s)
      let rows := Palette.indexed f w 2048
      unless used == Palette.Pool.used rows && used ≤ legacy && (k != 16 || used == 1330) do
        throw <| IO.userError "size"
      let mut checked := 0
      let mut successful := 0
      for n in [4:25] do
        let pop := population w.depths n
        for i in [:pop] do
          let x := w.fetch n i
          unless Palette.resolve rows n i n == some (Palette.image x) do
            throw <| IO.userError "mask"
          checked := checked+1
          if i%43 != 0 && i+1 != pop then continue
          let localID := 127*pop+i
          let some y := d.get n localID | throw <| IO.userError "dictionary"
          let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
          let b := Brotli.Singleton.encode file n (63*d.capacity n+localID) y.length
          unless raw.inflate s.context false n a == some x &&
              full.inflate s.context true y.length b == some y &&
              (raw.inflate s.context false (n-1) a).isNone &&
              (full.inflate s.context true (y.length-1) b).isNone do
            throw <| IO.userError "stream"
          successful := successful+1
      IO.println s!"{j},{k},{used},{legacy},13504,{checked},{successful},{successful},{2*successful}"

end Experiments.MLSuiteStudy
