import RCompress.Formats.Container.TileMinimum

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "suffix_bytes,count,probes,accepted,rejected,widest_visible_resources"
  for n in List.range 13 ++ [16,24,32,48,64] do
    let indices := codes n
    let trials := min 96 (count n)
    let mut hits := 0
    let mut probes := 0
    let mut largest := 0
    for i in [0:trials] do
      let a := (indices.unrank i).val
      let start := initial .main a
      let targets := if n ≤ 12 then List.range trials else [0,i,(count n)-1]
      for j in targets do
        let b := (indices.unrank j).val
        let tail := Trailing.appendix (source b)
        let accepted := Gaps.Accept {} std start tail
        let result := Stream.Extraction.decode {} std 0 Stream.full [start,tail]
        unless accepted == (i == j) && result.isSome == accepted do
          throw <| IO.userError "bit"
        if let some (out,left) := result then
          unless left == 0 && out.volume == 0 do throw <| IO.userError "credit"
          largest := max largest out.visible.length
          hits := hits+1
        probes := probes+1
    IO.println s!"{n},{indices.count},{probes},{hits},{probes-hits},{largest}"
