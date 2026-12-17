import RCompress.Formats.Brotli.Snapshots.BoundedSupport

namespace Experiments.MKClipStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  IO.println "length,profiles,capacities,accepted,full,rejected"
  for n in [:8] do
    let mut accepted := 0
    let mut full := 0
    let mut missed := 0
    for k in [:4^n] do
      let xs := (List.range n).map fun i => UInt64.ofNat (k/4^i%4)
      for limit in [:6] do
        match limited limit xs with
        | some book =>
          unless book.length ≤ limit && book == xs.eraseDups.reverse do
            throw <| IO.userError "bound"
          for i in [:n+1] do
            let value := (Palette.ranks book xs)[i]?.bind fun j => book[j]?
            unless value == xs[i]? do throw <| IO.userError "read"
          if limit == book.length then full := full+1
          accepted := accepted+1
        | none => missed := missed+1
    IO.println s!"{n},{4^n},6,{accepted},{full},{missed}"

end Experiments.MKClipStudy
