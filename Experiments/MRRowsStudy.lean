import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Order.RangeIntegration

namespace Experiments.MRRowsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Ranges.builder defaultPolicy .flat
  let file := Shared.Masks.Repeated.file
  let l := Shared.Masks.Repeated.lib s
  let dict := Shared.Search.Length.Saturated.dict s
  IO.println "cap,length,words,retained,ordinary,shared,refusals,misses"
  for cap in [257,2048] do
    let plan := Shared.Masks.Inspect.dispatch (fun _ _ => cap) 0
    let jobs := plan l file.tables.map.pairs
    let area := Palette.Pool.cost (Palette.Pool.allocate f l jobs)
    let raw := Palette.install f cap (Brotli.ordinary s)
    let some installed := Palette.Pool.readFile f plan s false file.put | throw <| IO.userError "file"
    unless area ≤ 8*Shared.Masks.footprint l jobs && (cap < 2048 || area == 1276) do
      throw <| IO.userError "resident"
    for n in [4:25] do
      let pop := population s.dict.words.depths n
      let mut tests := 0
      let mut misses := 0
      for i in [:pop] do
        if i%17 != 0 && i+1 != pop && i != cap && i+1 != cap then continue
        let xs := s.dict.words.fetch n i
        let rank := ((i+13*n)%255)*pop+i
        let some out := dict.get n rank | throw <| IO.userError "word"
        let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
        let b := Brotli.Singleton.encode file n ((i%64)*dict.capacity n+rank) n
        unless raw.inflate s.context false n a == some xs &&
            installed.inflate s.context true n b == some out &&
            (raw.inflate s.context false (n-1) a).isNone &&
            (installed.inflate s.context true (n-1) b).isNone do throw <| IO.userError "stream"
        tests := tests+1
        if cap ≤ i then misses := misses+1
      IO.println s!"{cap},{n},{pop},{area},{tests},{tests},{2*tests},{misses}"

end Experiments.MRRowsStudy
