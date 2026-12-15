import RCompress.Formats.Container.TileAggregate

open RCompress RCompress.Container Tiles Tiles.Aggregate

def main : IO Unit := do
  IO.println "through_extent,population,tests,bits,rank_only,separate_with_extent"
  for n in List.range 14 ++ [16,24,32,48,64,80,96,99,100,101,102,103,104,128,256] do
    let cap := offset (n+1)
    let expected := ((roll base n).step.three-1)/2
    let all := if n ≤ 13 then (List.range (n+1)).flatMap words else []
    unless cap == expected && (n > 13 || all.length == cap) &&
        (Aggregate.read n cap).isNone do throw <| IO.userError "population"
    let probes := min cap 513
    for i in [0:probes] do
      let index := i*(cap-1)/(probes-1)
      let some ts := Aggregate.read n index | throw <| IO.userError "unrank"
      unless Aggregate.save ts == index && span ts ≤ n &&
          (n > 13 || ts ∈ all) do throw <| IO.userError "rank"
    let bits := if cap == 1 then 0 else (cap-1).log2+1
    let extentBits := if n == 0 then 0 else n.log2+1
    IO.println s!"{n},{cap},{probes},{bits},{Density.fast n},{Density.fast n+extentBits}"
