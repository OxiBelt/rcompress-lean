import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Pages.PagedDecoder

namespace Experiments.MLProofStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  let file := Shared.Masks.Repeated.file
  let plan := Shared.Masks.cover Shared.Masks.Repeated.quota
  let pool := Palette.Pool.allocate standardRows (Shared.Masks.Repeated.lib s)
    (plan (Shared.Masks.Repeated.lib s) file.tables.map.pairs)
  let used := Palette.Pool.cost pool
  let rows := Palette.indexed standardRows w 2048
  let plain := Palette.install standardRows 2048 (Brotli.ordinary s)
  let some full := Palette.Pool.readFile standardRows plan s false file.put
    | throw <| IO.userError "file"
  unless used == 1935 && Palette.Pool.used rows == used do throw <| IO.userError "storage"
  IO.println "length,words,pooled,checked,ordinary,shared,refused"
  for n in [4:25] do
    let count := population w.depths n
    let mut wires := 0
    for i in [:count] do
      let xs := w.fetch n i
      unless Palette.resolve rows n i n == some (Palette.image xs) do
        throw <| IO.userError "mask"
      if i%25 != 0 && i+1 != count then continue
      let ordinary := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
      let custom := Brotli.Singleton.encode file n ((i%64)*(255*count)+i) n
      unless plain.inflate s.context false n ordinary == some xs &&
          full.inflate s.context true n custom == some xs &&
          (plain.inflate s.context false (n-1) ordinary).isNone &&
          (full.inflate s.context true (n-1) custom).isNone do
        throw <| IO.userError "payload"
      wires := wires+1
    IO.println s!"{n},{count},{used},{count},{wires},{wires},{2*wires}"

end Experiments.MLProofStudy
