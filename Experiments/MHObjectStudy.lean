import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign

namespace Experiments.MHObjectStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Masks.Repeated.file
  let raw := f.put
  let some restored := Shared.File.read false raw | throw <| IO.userError "file"
  unless restored == f do throw <| IO.userError "file round trip"
  let l := Masks.Repeated.lib s
  let b := f.tables.map.pairs
  let d := Search.Length.Saturated.dict s
  IO.println "layout,charge,grouped,fileBytes,slots,standalone,base,checks,wireBytes"
  for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
    for tax in [0,1024,16320] do
      let plan := Inspect.dispatch Masks.Repeated.quota tax
      let xs := plan l b
      let path := Inspect.select l b (Inspect.marks l b) tax
      let total := slots (allocate m l xs)
      let own := standalone l xs
      unless total == 13504 && own == 864256 && reuse l xs == 850752 do
        throw <| IO.userError "allocation"
      let some prepared := Masks.loadFile m plan s false raw | throw <| IO.userError "load"
      for n in [4,6,8,12,24] do
        let mut cases := 0
        let mut size := 0
        let pop := population d.words.depths n
        for origin in [:64] do
          for rank in [0,1,127,254] do
            for word in [0,pop-1] do
              let localID := rank*pop+word
              let some output := d.get n localID | throw <| IO.userError "word"
              let id := origin*d.capacity n+localID
              let input := Brotli.Singleton.encode f n id output.length
              let result := prepared.inflate s.context true output.length input
              unless result == some output && result == Shared.inflate s f output.length input &&
                  (prepared.inflate s.context true (output.length-1) input).isNone do
                throw <| IO.userError "decode"
              cases := cases+1
              size := size+input.length
        IO.println s!"{key},{tax},{path == .grouped},{raw.length},{total},{own},{n},{cases},{size}"

end Experiments.MHObjectStudy
