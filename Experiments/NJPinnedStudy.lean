import RCompress.Formats.Zstd.Catalogue.Allocation.FixedDefault

namespace Experiments.NJPinnedStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "explicitDefault,requestedZero,pool,usable,possible,zeroTaken,charge"
  for explicitDefault in [false,true] do
    let ids := (if explicitDefault then [0] else []) ++ [1,13,65536]
    for zero in [false,true] do
      let queried := (if zero then [0] else []) ++ List.replicate 7 65536 ++ [13,1,1]
      let fs := queried.map (fun i => Frame.standard ⟨131072,i,none,false⟩ [] none)
      for m in [0:7] do
        let pool := [0,1,256,65536,2^31,2^32-1].take m
        let slots := usable fs ids pool
        let f := allocate fs ids pool
        let image := ids.map f
        let possible := decide (ids.length ≤ slots.length)
        let captured := image.contains 0
        if possible then
          unless image.eraseDups.length == ids.length && image.all slots.contains &&
              (!zero || explicitDefault || (!captured && f 0 == 0)) do
            throw <| IO.userError "default changed"
        let cost := if possible then toString (fieldCost f fs) else "unavailable"
        let zeroTaken := if possible then toString captured else "unavailable"
        IO.println s!"{explicitDefault},{zero},{m},{slots.length},{possible},{zeroTaken},{cost}"

end Experiments.NJPinnedStudy
