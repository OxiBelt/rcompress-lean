import RCompress.Formats.Zstd.Frames
import RCompress.Formats.Zstd.Catalogue.Allocation.FrequencyBill

namespace Experiments.NJCountStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "distinct,requests,shape,observedKeys,canonicalBytes,reverseBytes"
  for n in [1,2,4,8,16,32,64,128] do
    let ids := List.range n
    for m in [0,1,2,7,31,256,1024] do
      for shape in ["cycle","fixed","skew"] do
        let xs := (List.range m).map fun j => match shape with
          | "cycle" => j%n
          | "fixed" => n-1
          | _ => if j%13 == 0 then j%n else 0
        let counts := fun i => xs.count i
        let price := fun i => Relabel.charge (i*1024)
        let other := fun i => price (n-1-i)
        let a := weighted price counts ids
        let b := weighted other counts ids
        unless a == (xs.map price).sum && b == (xs.map other).sum &&
            (ids.map counts).sum == xs.length do throw <| IO.userError "histogram"
        IO.println s!"{n},{m},{shape},{xs.eraseDups.length},{a},{b}"

end Experiments.NJCountStudy
