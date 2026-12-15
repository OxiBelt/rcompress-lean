import RCompress.Formats.Container.PacketCredit

import RCompress.Experiments.DirectoryInputs

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace LCreditStudy

def corpus :=
  [("compact",Store.compact {} []),
   ("indexed",Store.complete {} [1,2,3]),
   ("hidden",Builder.emit {} [data .whole [65,66] .raw hiddenFlags]),
   ("annotated",Builder.emit {} (annotated Access.Examples.key)),
   ("dictionary",rawRepeat [1,2,3,4] 128),
   ("interrupted",keepPair Experiments.Interrupt.five 10 2 3),
   ("sibling",keepPair Experiments.Interrupt.five 10 2 3 true),
   ("earlier",Access.Examples.early 4),
   ("long-pad",Builder.emit {} [.padding 256,data .whole [44]])]

def run (p : Policy) (std : Brotli.Standard) (label : String) (xs : Bytes) : IO Unit := do
  let some f := inspect p.profile xs | throw <| IO.userError "layout"
  let n := declared f.entries
  let m := (f.chunks.map Chunk.payloadSize).max?.getD 0
  let some a := extract p std n xs | throw <| IO.userError s!"contents {label}"
  unless m == Extraction.peak f.chunks do throw <| IO.userError "maximum"
  let mut calls := 0
  let mut success := 0
  for credit in [0,n-1,n,n+1,n+1000].eraseDups do
    for cap in [0,m-1,m,m+1,full].eraseDups do
      let want := if credit ≥ n && cap ≥ m then some (a,credit-n) else none
      for i in [0:xs.length+1] do
        let parts := [xs.take i,[],xs.drop i]
        unless Extraction.decode p std credit cap parts == want do
          throw <| IO.userError s!"invoice {label}/{i}/{credit}/{cap}"
        calls := calls+1
        if want.isSome then success := success+1
  IO.println s!"{label},{xs.length},{n},{m},{a.volume},{a.visible.flatten.length},{calls},{success}"

end LCreditStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "RFC tables"
  let p : Policy := {key := some Access.Examples.key}
  IO.println "case,wire,total,body_max,resources,visible,tests,accepted"
  for (name,xs) in LCreditStudy.corpus do LCreditStudy.run p std name xs
