import RCompress.Formats.Brotli.Snapshots.CombinedStep

namespace Experiments.MKPushStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  IO.println "capacity,seen,next,hits,new,overflow,maxCost"
  for cap in [0,1,2,4,8,16,32,64] do
    for n in [:cap+1] do
      let vs := (List.range n).map fun i => UInt64.ofNat (3*i+1)
      let s : Online.Buffer := ⟨vs.toArray,(List.range n).toArray,n*(n-1)/2⟩
      let mut hits := 0
      let mut new := 0
      let mut overflow := 0
      let mut high := 0
      for x in vs ++ [0,UInt64.ofNat (2^63)] do
        match Online.add cap s x with
        | none =>
          unless n == cap && !vs.contains x do throw <| IO.userError "stopped"
          overflow := overflow+1
        | some out =>
          let ref := (vs++[x]).eraseDups
          unless out.table.toList == ref && out.stream.toList == Palette.ranks ref (vs++[x]) &&
              out.comparisons ≤ (n+1)*cap do throw <| IO.userError "append"
          if vs.contains x then hits := hits+1 else new := new+1
          high := max high (out.comparisons-s.comparisons)
      IO.println s!"{cap},{n},{n+2},{hits},{new},{overflow},{high}"

end Experiments.MKPushStudy
