import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Order.MaskDecode

namespace Experiments.MTReadStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let file := Shared.Masks.Repeated.file
  let l := Shared.Masks.Repeated.lib s
  let plan := Shared.Masks.Inspect.dispatch Shared.Masks.Repeated.quota 0
  let jobs := plan l file.tables.map.pairs
  let dict := Shared.Search.Length.Saturated.dict s
  IO.println "mode,length,words,payload,positive,underflow"
  for (mode,name) in [(Gather.immediate,"immediate"),(.delayed,"delayed")] do
    let f := Scored.builder mode defaultPolicy .flat
    let total := Palette.Pool.cost (Palette.Pool.allocate f l jobs)
    unless total == 1276 do throw <| IO.userError "mask count"
    let raw := Palette.install f 2048 (Brotli.ordinary s)
    let some full := Palette.Pool.readFile f plan s false file.put | throw <| IO.userError "file"
    for n in [4:25] do
      let pop := population s.dict.words.depths n
      let mut passed := 0
      for i in [:pop] do
        if i%17 != 0 && i+1 != pop then continue
        let xs := s.dict.words.fetch n i
        let rank := ((i+13*n)%255)*pop+i
        let some out := dict.get n rank | throw <| IO.userError "word"
        let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
        let b := Brotli.Singleton.encode file n ((i%64)*dict.capacity n+rank) n
        unless raw.inflate s.context false n a == some xs && full.inflate s.context true n b == some out &&
            (raw.inflate s.context false (n-1) a).isNone &&
            (full.inflate s.context true (n-1) b).isNone do throw <| IO.userError "stream"
        passed := passed+2
      IO.println s!"{name},{n},{pop},{total},{passed},{passed}"

end Experiments.MTReadStudy
