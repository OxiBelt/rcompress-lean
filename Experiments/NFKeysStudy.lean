import RCompress.Algorithms.Checkpoint.BoundaryKey

namespace Experiments.NFKeysStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "source,reach,blocks,singleChanges,distinguishable,hidden"
  let p := Limits.mk 32 1 64
  for n in [1,2,3,4,8,16,32,40] do
    let h := (List.range n).map (fun i => (i*53+6).toUInt8)
    let d := min 32 n
    for r in [0,1,2,4,7,8,16,31,32] do
      let mut total := 0
      let mut used := 0
      let blocks := [[],[Token.lit 33],[Token.copy d 3],[Token.copy 1 7],
        [Token.lit 0,Token.copy d 1,Token.copy d 2],[Token.copy d 3,Token.copy d 13]]
      for ts in blocks do
        let old := observe p r h ts
        let positions := addresses n r ts
        let mut changed := 0
        for i in [0:n] do
          let g := h.set i (h[i]?.getD 0 + 1)
          let eq := key n r ts h == key n r ts g
          unless old.isSome && eq == (old == observe p r g ts) &&
              (!eq) == positions.contains (n-1-i) do throw <| IO.userError "class"
          if !eq then changed := changed+1
          total := total+1
        unless changed == positions.length do throw <| IO.userError "unobservable address"
        used := used+changed
      IO.println s!"{n},{r},{blocks.length},{total},{used},{total-used}"

end Experiments.NFKeysStudy
