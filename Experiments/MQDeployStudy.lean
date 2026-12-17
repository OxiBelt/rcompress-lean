import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Order.SharedPeriod

namespace Experiments.MQDeployStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Prune.builder independent defaultPolicy Tail.periods .flat
  let file := Shared.Masks.Repeated.file
  let l := Shared.Masks.Repeated.lib s
  let plan := Shared.Masks.Inspect.dispatch Shared.Masks.Repeated.quota 0
  let need := plan l file.tables.map.pairs
  let pooled := Palette.Pool.cost (Palette.Pool.allocate f l need)
  let raw := Palette.install f 2048 (Brotli.ordinary s)
  let some full := Palette.Pool.readFile f plan s false file.put | throw <| IO.userError "file"
  let dict := Shared.Search.Length.Saturated.dict s
  unless pooled == 1276 && pooled ≤ 8*Shared.Masks.footprint l need do throw <| IO.userError "layout"
  IO.println "length,words,pooled,ordinary,shared,refused"
  for n in [4:25] do
    let w := s.dict.words
    let pop := population w.depths n
    let mut checks := 0
    for i in [:pop] do
      if i%17 != 0 && i+1 != pop then continue
      let xs := w.fetch n i
      let rank := ((i+13*n)%255)*pop+i
      let some out := dict.get n rank | throw <| IO.userError "word"
      let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
      let b := Brotli.Singleton.encode file n ((i%64)*dict.capacity n+rank) n
      unless raw.inflate s.context false n a == some xs && full.inflate s.context true n b == some out &&
          (raw.inflate s.context false (n-1) a).isNone &&
          (full.inflate s.context true (n-1) b).isNone do throw <| IO.userError "stream"
      checks := checks+1
    IO.println s!"{n},{pop},{pooled},{checks},{checks},{2*checks}"

end Experiments.MQDeployStudy
