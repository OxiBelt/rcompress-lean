import RCompress.Formats.Brotli.Snapshots.LocalLabels

namespace Experiments.MKReadStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  IO.println "length,strings,books,reads,missing,changedLabels"
  for n in [:9] do
    let mut checked := 0
    let mut missing := 0
    let mut changed := 0
    for k in [:4^n] do
      let vs := (List.range n).map fun i => UInt64.ofNat (k/4^i%4)
      let base := Palette.support vs
      let original := Palette.ranks base vs
      for book in [base,base.reverse] do
        let ids := Palette.ranks book vs
        if ids != original then changed := changed+1
        unless ids.eraseDups.length == book.length do throw <| IO.userError "hole"
        for i in [:n+1] do
          let got := ids[i]?.bind (fun j => book[j]?)
          unless got == vs[i]? do throw <| IO.userError "read"
          if got.isSome then checked := checked+1 else missing := missing+1
    IO.println s!"{n},{4^n},{2*4^n},{checked},{missing},{changed}"

end Experiments.MKReadStudy
