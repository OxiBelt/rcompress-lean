import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.Order.PrefixDeployment

namespace Experiments.MNTestsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Pages.builder .flat
  let w := s.dict.words
  let rows := Palette.indexed f w 2048
  let file := Shared.Masks.Repeated.file
  let l := Shared.Masks.Repeated.lib s
  let plan := Shared.Masks.Inspect.dispatch Shared.Masks.Repeated.quota 0
  let area := Palette.Pool.allocate f l (plan l file.tables.map.pairs)
  let total := Palette.Pool.cost area
  let raw := Palette.install f 2048 (Brotli.ordinary s)
  let some full := Palette.Pool.readFile f plan s false file.put | throw <| IO.userError "table"
  let dict := Shared.Search.Length.Saturated.dict s
  unless total == 1324 && Palette.Pool.used rows == total do throw <| IO.userError "storage"
  IO.println "length,words,bytes,pooled,ordinal,ordinary,shared,refused"
  for n in [4:25] do
    let pop := population w.depths n
    let some bank := rows[n-4]? | throw <| IO.userError "length"
    let mut checks := 0
    for i in [:pop] do
      let xs := w.fetch n i
      unless bank.load i n == some (Palette.image xs) do throw <| IO.userError "labels"
      if i%17 != 0 && i+1 != pop then continue
      let rank := ((i+13*n)%255)*pop+i
      let some out := dict.get n rank | throw <| IO.userError "word"
      let a := Brotli.Singleton.encode Brotli.Singleton.emptyFile n i n
      let b := Brotli.Singleton.encode file n ((i%64)*dict.capacity n+rank) n
      unless raw.inflate s.context false n a == some xs && full.inflate s.context true n b == some out &&
          (raw.inflate s.context false (n-1) a).isNone &&
          (full.inflate s.context true (n-1) b).isNone do throw <| IO.userError "stream"
      checks := checks+1
    IO.println s!"{n},{pop},{bank.payload},{total},{pop},{checks},{checks},{2*checks}"

end Experiments.MNTestsStudy
