import RCompress.Formats.Container.TileCutCount

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "ordering_bit,block,first,exclusive,cases,max_prefix"
  let ends := [0,9,9+Aggregate.offset 104,9+Aggregate.offset 104+Aggregate.offset 100,
    9+Aggregate.offset 104+2*Aggregate.offset 100,Cut.catalogue.count]
  for c in [Convention.main,.ordering] do
    for k in [:5] do
      let low := ends[k]!
      let high := ends[k+1]!
      let cases := min 257 (high-low)
      let mut peak := 0
      for j in [:cases] do
        let r := low + (high-low-1)*j/(cases-1)
        let q := Cut.catalogue.unrank r
        let xs := Cut.bytes c q
        let some m := Packets.consume c xs | throw <| IO.userError "unreachable"
        unless m == Cut.machine c q && r == Cut.serial m && r == Cut.catalogue.rank q do
          throw <| IO.userError "state"
        peak := max peak xs.length
      IO.println s!"{c == .ordering},{k},{low},{high},{cases},{peak}"
