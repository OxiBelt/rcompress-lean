import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.PageSelection

namespace Experiments.MLBuildStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  let periods := [8,16,32,64,128,256,512,1024]
  IO.println "base,cap,words,analysis,period,order,global,selected,representatives,retained"
  for n in [4:25] do
    let pop := population w.depths n
    for cap in [0,8,64,256,2048] do
      let vs := Palette.labels .flat (Palette.batch w cap n)
      let book := vs.eraseDups
      let best := Page.choose vs book periods
      let table := Page.charge (book.map UInt64.toNat)
      let raw := Page.charge (Palette.ranks book vs)
      let mut low := raw+table
      for order in Page.menu do
        let arranged := Page.rearrange vs book order
        for p in periods do
          let some packed := Page.compile p arranged vs | throw <| IO.userError "store"
          low := min low packed.bytes
      unless best.bytes+table == low && vs.length == min cap pop do
        throw <| IO.userError "selection"
      IO.println s!"{n},{cap},{vs.length},{(Page.offers vs book periods).length},{best.size},{Page.menu.idxOf best.order},{raw},{best.bytes},{table},{low}"

end Experiments.MLBuildStudy
