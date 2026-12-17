import RCompress.Formats.Shared.Search.Trade.InstalledRoute

namespace Experiments.MAAgendaStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

open Shared.Search.Trade.Frozen

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let inputs := [4,6,12,22].flatMap fun n =>
    (List.range 5).filterMap (s.dict.get n)
  IO.println "base,cap,entries,setup,work,bits,requests,hits"
  for n in [4,6,12,22,30] do
    let direct := Share.atBase (Share.static .project) n s.dict
    for cap in [0,65536,262144,1048576] do
      let page := Frozen.build inputs cap (preference 0 1) n s.dict
      let mut hits := 0
      let q := page.shelf
      for x in inputs do
        let got := q.ask x
        unless got == direct.ask x do throw <| IO.userError "resident"
        if got.isSome then hits := hits+1
      unless page.billed.bits ≤ cap &&
          page.entries.length == (if n > 24 then 0 else 121) do throw <| IO.userError "bill"
      let c := page.billed
      IO.println s!"{n},{cap},{page.entries.length},{c.setup},{c.work},{c.bits},{inputs.length},{hits}"

end Experiments.MAAgendaStudy
