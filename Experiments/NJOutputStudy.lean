import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Allocation.ImplicitCounterexample
import RCompress.Formats.Zstd.Catalogue.Allocation.ShrinkSeries

namespace Experiments.NJOutputStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "counts,implicit,permutations,feasible,decoded,minimumBytes,maximumBytes"
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let ids := [13,32768,65536]
  let es := ids.map fun i => namedFile i 1 (List.replicate 8 (i%251).toUInt8)
  let .ok source := provision cfg es | throw <| IO.userError "source"
  for frequencies in [[1,1,1],[5,2,1],[1,2,5],[2,0,4]] do
    let mut pieces := []
    for (i,n) in ids.zip frequencies do
      let some raw := Dict.Echo.command i 7 | throw <| IO.userError "echo"
      pieces := pieces ++ List.replicate n raw
    for extra in [false,true] do
      let xs := (if extra then twoLiterals else []) ++ pieces.flatten
      let some fs := readSeries (pieces.length+1) xs | throw <| IO.userError "parse"
      let some out := Zstd.decode source.settings 1000 xs | throw <| IO.userError "reference"
      let pool := [0,1,256,65536]
      let mut candidates := 0
      let mut count := 0
      let mut lo := xs.length*2
      let mut hi := 0
      for a in pool do
        for b in pool do
          for d in pool do
            if a != b && a != d && b != d then
              candidates := candidates+1
              let targets := [a,b,d]
              if targets.all (usable fs ids pool).contains then
                let some (store,ys) := remap source es (pairUp ids targets) xs
                  | throw <| IO.userError "remap"
                unless Zstd.decode store.settings 1000 ys == some out do throw <| IO.userError "changed"
                count := count+1
                lo := min lo ys.length
                hi := max hi ys.length
      let name := String.intercalate "-" (frequencies.map toString)
      IO.println s!"{name},{extra},{candidates},{if extra then 6 else 24},{count},{lo},{hi}"

end Experiments.NJOutputStudy
