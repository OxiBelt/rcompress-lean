import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.Pages.PageFootprint

namespace Experiments.MLProbeStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,page,slots,storage,zero,width1,width2,width3,width4,labelBytes,headerBytes"
  for n in [4:25] do
    let ws := (List.range (population w.depths n)).map (w.fetch n)
    let vs := Palette.labels .compact ws
    let book := vs.eraseDups.mergeSort fun a b => vs.count a ≥ vs.count b
    let indices := Palette.ranks book vs
    for p in [16,32,64,128,256] do
      let some a := Page.store p indices | throw <| IO.userError "store"
      let mut hist : Array Nat := Array.replicate 5 0
      let mut bytes := 0
      for (k,i) in indices.zipIdx do
        let width := a.localWidth i
        let amount := a.span i
        unless a.get i == some k && width ≤ 4 && amount ≤ 2 &&
            (amount == 0) == (width == 0) do throw <| IO.userError "access"
        hist := hist.modify width Nat.succ
        bytes := bytes+amount
      let stats := String.intercalate "," (hist.toList.map toString)
      IO.println s!"{n},{p},{indices.length},{a.bytes},{stats},{bytes},{3*indices.length}"

end Experiments.MLProbeStudy
