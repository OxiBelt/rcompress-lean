import RCompress.Core.Fields
import RCompress.Formats.Brotli.Snapshots.DisjointTails

namespace Experiments.MIUniqueStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "tail,shift,ferment,branches,terms,minBranch,maxBranch"
  for n in [:11] do
    for a in [:4] do
      for b in [:3] do
        let q := (a,b)
        let mut seen : Std.HashSet Nat := ∅
        let mut lo := 2^(2*n)
        let mut hi := 0
        let rs := Snapshots.edges n q
        for r in rs do
          let sub := language n r
          lo := min lo sub.length
          hi := max hi sub.length
          for z in sub do
            let p := Snapshots.emit q z
            let key := Wire.value (p.1++p.2)
            unless arrival z == r && !seen.contains key do throw <| IO.userError "collision"
            seen := seen.insert key
        unless seen.size == (language (n+1) q).length do throw <| IO.userError "count"
        IO.println s!"{n},{a},{b},{rs.length},{seen.size},{lo},{hi}"

end Experiments.MIUniqueStudy
