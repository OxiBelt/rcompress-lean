import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.PageMenu

namespace Experiments.MLChoiceStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,menu,period,order,experiments,lowest,bytes,reads"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let base := vs.eraseDups
    for (tests,key) in [[],[0],[16,16,64],Page.pageWidths].zipIdx do
      let some row := Page.selected vs base tests | throw <| IO.userError "materialize"
      let best := Page.choose vs base tests
      let mut low := 8*vs.length+65536
      let mut checked := 0
      for order in Page.menu do
        for p in 0::tests do
          let some other := Page.realize p (rearrange vs base order) vs
            | throw <| IO.userError "offer"
          low := min low other.bytes
          checked := checked+1
      unless low == row.bytes && checked == 3*(1+tests.length) do
        throw <| IO.userError "minimum"
      for (v,i) in vs.zipIdx do
        unless row.load i == some v do throw <| IO.userError "read"
      IO.println s!"{n},{key},{best.size},{Page.menu.idxOf best.order},{checked},{low},{row.bytes},{vs.length}"

end Experiments.MLChoiceStudy
