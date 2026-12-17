import RCompress.Formats.Zlib.Preset.RecoveryCost

namespace Experiments.NDCostStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "entries,lists,visits,positive,exhaustive,partial,stopped"
  let values : Array (Option Bytes) := #[none,some [],some [1],some [2]]
  for n in [:8] do
    let mut visits := 0
    let mut hits := 0
    let mut saved := 0
    let mut conflict := 0
    for i in [:4^n] do
      let xs := (List.range n).map fun j => (values[i/4^j%4]?).getD none
      let m := Project.measure id .absent xs
      let cut := ((List.range (n+1)).find? fun j =>
        ((xs.take j).filterMap id).eraseDups.length > 1).getD n
      unless cut == m.called && m.answer == Catalogue.solve id xs &&
          m.positive == (xs.take cut).countP Option.isSome do throw <| IO.userError "count"
      visits := visits+m.called
      hits := hits+m.positive
      if cut < n then saved := saved+1
      if m.answer == .ambiguous then conflict := conflict+1
    IO.println s!"{n},{4^n},{visits},{hits},{n*4^n},{saved},{conflict}"

end Experiments.NDCostStudy
