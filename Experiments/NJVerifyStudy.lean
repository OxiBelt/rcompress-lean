import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Allocation.ImplicitCounterexample
import RCompress.Formats.Zstd.Catalogue.Allocation.EndToEndAllocation

namespace Experiments.NJVerifyStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "counts,implicit,slots,choices,oldBytes,minimum,selected,optimalTies,decoded"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let ids := [65536,13,65535]
  let es := ids.map (fun i => namedFile i 1 (List.replicate 8 (i%251).toUInt8))
  let .ok a := provision c es | throw <| IO.userError "send"
  for counts in [[1,1,1],[5,2,1],[1,2,5],[4,0,2],[1,13,1]] do
    let mut pieces := []
    for (i,n) in ids.zip counts do
      let some wire := Dict.Echo.command i 7 | throw <| IO.userError "command"
      pieces := pieces ++ List.replicate n wire
    for extra in [false,true] do
      let xs := (if extra then twoLiterals else []) ++ pieces.flatten
      let some fs := readSeries (pieces.length+1) xs | throw <| IO.userError "parse"
      let some out := Zstd.decode a.settings 1000 xs | throw <| IO.userError "source"
      for pool in [[0,1,256,65536],[2^31,65536,2,0,1]] do
        let rows := candidates fs ids pool
        let some (ds,ys) := Allocation.bundle c es pool out.length xs | throw <| IO.userError "plan"
        let parts := ys.map (fun b => [b])
        unless decodeWith c ds out.length parts == some out &&
            (decodeWith c ds (out.length-1) parts).isNone do throw <| IO.userError "receiver"
        let mut best := xs.length*2
        let mut winners := 0
        for row in rows do
          let some (b,zs) := remap a es (pairUp ids row) xs | throw <| IO.userError "candidate"
          unless Zstd.decode b.settings out.length zs == some out do throw <| IO.userError "wire"
          if zs.length < best then
            best := zs.length
            winners := 1
          else if zs.length == best then winners := winners+1
        unless best == ys.length do throw <| IO.userError "exhaustive"
        let name := String.intercalate "-" (counts.map toString)
        IO.println s!"{name},{extra},{pool.length},{rows.length},{xs.length},{best},{ys.length},{winners},{out.length}"

end Experiments.NJVerifyStudy
