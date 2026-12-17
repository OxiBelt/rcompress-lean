import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Search.WinningWire

namespace Experiments.LXPacketStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Saturated.file
  let raw := f.put
  let d := Saturated.dict s
  let ix := prepareIndex fewer s f
  IO.println "base,targets,shortRejected,total,maxBytes,earlier"
  unless (ix.write []).isNone && (ix.write (List.replicate 542 0)).isNone do
    throw <| IO.userError "domain"
  for n in [4:25] do
    let w := (band d n).size
    let mut total := 0
    let mut high := 0
    let mut earlier := 0
    for r in [0,1,127,128,254] do
      for i in [0,1,w/2,w-1] do
        let id := i+w*r
        let some out := d.get n id | throw <| IO.userError "id"
        let some wire := ix.write out | throw <| IO.userError "lost"
        let some e := winner 0 ix.books out | throw <| IO.userError "winner"
        unless Shared.decompress s false raw n wire == some out &&
            Shared.decompress s false raw (n-1) wire == none && e.base == n && e.id ≤ id do
          throw <| IO.userError "payload"
        if e.id < id then earlier := earlier+1
        total := total+wire.length
        high := max high wire.length
    IO.println s!"{n},20,20,{total},{high},{earlier}"

end Experiments.LXPacketStudy
