import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.CompleteRows
import RCompress.Formats.Brotli.Snapshots.Order.TransformDeployment

namespace Experiments.MOTryStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,period,labels,pages,cap,mode,extra,scan,setup,saved,width,checks"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let base := vs.eraseDups
    let k := base.length
    let ids := Palette.ranks base vs
    for u in Page.Ends.units do
      if ids.length ≤ 8*u then continue
      let ps := Page.splitRows (8*u) ids
      let b := ps.length
      let some oracle := synthesize k ps | throw <| IO.userError "envelope"
      let ref := summarize k ps
      let rates := Zeta.units
      for cap in [0,4096,131072] do
        let mode := Mode.pick rates k 1 b cap
        let bank := Access.batch rates 1 cap ref
        let selected := adaptive rates cap k ps
        unless selected == some oracle && bank.extra == Mode.bytes k mode &&
            bank.extra ≤ cap do throw <| IO.userError "adaptive"
        let bonus := fun i : Nat => (i+3)%7
        let x := OrderDP.packed.optimize k (fun i => bank.query i+bonus i)
        let y := OrderDP.packed.optimize k (fun i => ref.gain i+bonus i)
        unless x == y do throw <| IO.userError "secondary"
        let old := rates.scan k 1 b
        let cost := Mode.work rates k 1 b mode
        let id := match mode with
          | .linear => "scan" | .u8 => "byte" | .u16 => "word"
        let score := sumWidth ps oracle.rev.reverse
        IO.println s!"{n},{u*8},{k},{b},{cap},{id},{bank.extra},{old},{cost},{old-cost},{score},{2}"

end Experiments.MOTryStudy
