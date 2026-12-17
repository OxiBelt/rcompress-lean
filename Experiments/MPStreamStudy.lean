import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Order.ShortDeployment

namespace Experiments.MPStreamStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let file := Shared.Masks.Repeated.file
  let l := Shared.Masks.Repeated.lib s
  let w := s.dict.words
  let dict := Shared.Search.Length.Saturated.dict s
  let f := Tail.builder defaultPolicy (fun _ => [1,2,3,4,6,8,16]) .flat
  IO.println "cap,retained,prior,raw,rows,ordinary,shared,refused,beyond"
  for cap in [33,129,257] do
    let plan := Shared.Masks.Inspect.dispatch (fun _ _ => cap) 0
    let jobs := plan l file.tables.map.pairs
    let area := Palette.Pool.allocate f l jobs
    let total := Palette.Pool.cost area
    let prior := Palette.Pool.cost (Palette.Pool.allocate (Pages.builder .flat) l jobs)
    let space := 8*Shared.Masks.footprint l jobs
    let raw := Palette.install f cap (Brotli.ordinary s)
    let some full := Palette.Pool.readFile f plan s false file.put | throw <| IO.userError "setup"
    unless total ≤ space && total ≤ prior do throw <| IO.userError "retained"
    let mut checks := 0
    let mut beyond := 0
    for n in [4:25] do
      let pop := population w.depths n
      let indices := [0,1,cap-1,cap,cap+1,pop/2,pop-1].eraseDups
      for i in indices do
        if i ≥ pop then continue
        let xs := w.fetch n i
        let rank := ((i+13*n)%255)*pop+i
        let some out := dict.get n rank | throw <| IO.userError "word"
        let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
        let b := Brotli.Singleton.encode file n ((i%64)*dict.capacity n+rank) n
        unless raw.inflate s.context false n a == some xs && full.inflate s.context true n b == some out &&
            (raw.inflate s.context false (n-1) a).isNone &&
            (full.inflate s.context true (n-1) b).isNone do throw <| IO.userError "stream"
        checks := checks+1
        if cap ≤ i then beyond := beyond+1
    IO.println s!"{cap},{total},{prior},{space},{21},{checks},{checks},{checks*2},{beyond}"

end Experiments.MPStreamStudy
