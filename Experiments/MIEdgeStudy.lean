import RCompress.Formats.Brotli.Snapshots.ClippedEdges

namespace Experiments.MIEdgeStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "remaining,shift,ferment,bytes,jumps,distinct,vanished"
  for n in [:33] do
    for a in [:4] do
      for b in [:3] do
        let q := (a,b)
        let next := Snapshots.edges n q
        let raw := (List.range 256).map fun i =>
          let x := UInt8.ofNat i
          let s := if a == 0 then (Rewrite.shift 0).unit x - 1 else a-1
          let f := if b == 0 then Rewrite.ferment.unit x - 1 else b-1
          (s,f)
        let distinct := raw.eraseDups
        let targets := (raw.map fun r => (min r.1 n,min r.2 n)).eraseDups
        unless next.length == targets.length && next.all targets.contains &&
            targets.all next.contains && next.length ≤ 5 do throw <| IO.userError "edges"
        IO.println s!"{n},{a},{b},256,{distinct.length},{next.length},{distinct.length-next.length}"

end Experiments.MIEdgeStudy
