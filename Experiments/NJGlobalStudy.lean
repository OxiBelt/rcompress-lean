import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Allocation.ImplicitCounterexample
import RCompress.Formats.Zstd.Catalogue.Allocation.ReceiverMinimum

namespace Experiments.NJGlobalStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "shape,frames,implicitDefault,pool,usable,sourceBytes,assignedBytesOrZero,emitted"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let ids := [65536,13,65535]
  let es := ids.map (fun i => namedFile i 1 (List.replicate 8 (i%251).toUInt8))
  let .ok a := provision c es | throw <| IO.userError "send"
  for counts in [[1,1,1],[5,2,1],[1,2,5],[4,0,2]] do
    let mut pieces := []
    for (i,n) in ids.zip counts do
      let some wire := Dict.Echo.command i 7 | throw <| IO.userError "command"
      pieces := pieces ++ List.replicate n wire
    for extra in [false,true] do
      let xs := (if extra then twoLiterals else []) ++ pieces.flatten
      let some fs := readSeries (pieces.length+1) xs | throw <| IO.userError "parse"
      let some expected := Zstd.decode a.settings 1000 xs | throw <| IO.userError "source"
      for n in [2,3,4,5] do
        let pool := [0,1,256,65536,2^31].take n
        let m := (usable fs ids pool).length
        let next := Allocation.optimize a es pool xs
        unless next.isSome == decide (3 ≤ m) do throw <| IO.userError "capacity"
        let mut size := 0
        if let some (b,ys) := next then
          unless Zstd.decode b.settings expected.length ys == some expected &&
              (Zstd.decode b.settings (expected.length-1) ys).isNone do
            throw <| IO.userError "credit"
          size := ys.length
        let name := String.intercalate "-" (counts.map toString)
        IO.println s!"{name},{fs.length},{extra},{n},{m},{xs.length},{size},{next.isSome}"

end Experiments.NJGlobalStudy
