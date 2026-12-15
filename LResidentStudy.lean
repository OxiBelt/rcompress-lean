import RCompress.Formats.Container.PacketRetention

import RCompress.Experiments.DirectoryInputs

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace LResidentStudy

def examples :=
  [("compact",Store.compact {} (List.replicate 64 1)),
   ("early",Access.Examples.early 4),
   ("bad-copy",Access.Examples.copiedWrong 4),
   ("dictionary",rawRepeat [1,2,3,4] 258),
   ("metadata",Builder.emit {} (annotated Access.Examples.key)),
   ("padding",Builder.emit {} [.padding 64,data .whole []])] ++
    [0,4,8,16].map (fun k =>
      (s!"gap-{k}",((Placement.Split.mk (List.replicate k (data .whole []))
        (List.replicate (16-k) (data .whole []))).emit {}).getD []))

def test (s : Brotli.Standard) (label : String) (xs : Bytes) (cap : Nat) : IO Unit := do
  let p : Policy := {key := some Access.Examples.key}
  let k := 262
  let mut saved := 0
  let mut maxQueue := 0
  let mut largest := 0
  let mut maxCharge := 0
  let mut tight := 0
  for i in [0:xs.length+1] do
    let parts := [xs.take i,[]]
    if let some state := Extraction.suspended p s k cap parts then
      if let some v := Extraction.ledger i state then
        let sum := v.headers+v.buffered
        unless v.delivered ≤ i && i-v.delivered < 9+min cap full &&
            v.buffered ≤ i-v.delivered && sum+5 ≤ i && 2*v.rows+v.buffered+5 ≤ i &&
            v.bank+v.remaining == k && v.collected ≤ v.bank do throw <| IO.userError "ledger"
        if sum+5 == i then tight := tight+1
        saved := saved+1
        maxQueue := max maxQueue v.headers
        largest := max largest sum
        maxCharge := max maxCharge v.bank
      else if 4 < i then throw <| IO.userError "late header"
  IO.println s!"{label},{cap},{xs.length+1},{saved},{maxQueue},{largest},{maxCharge},{tight}"

end LResidentStudy

def main : IO Unit := do
  IO.println "case,cap,checks,observations,max_queue,max_queue_and_word,max_decoded,tight"
  let some s := Brotli.standard | throw <| IO.userError "tables"
  for (label,xs) in LResidentStudy.examples do
    for cap in [4,16,64,full] do LResidentStudy.test s label xs cap
