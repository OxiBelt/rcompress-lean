import RCompress.Core.Fields
import RCompress.Formats.Brotli.Snapshots.OrdinalBijection

namespace Experiments.MJTotalStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let a := ((List.range 8).map Snapshots.counts).toArray
  let t : Table := fun n => Snapshots.read (a[n]?.getD #[])
  IO.println "length,state,rawPairs,admitted,rejected,holes"
  for n in [:8] do
    for i in [:12] do
      let q := Snapshots.state i
      let mut seen : Std.HashSet Nat := ∅
      let book := (language n q).toArray
      for raw in [:4^n] do
        let p := (Wire.low n raw,Wire.low n (raw/2^n))
        if let some code := encodePair t n q p then
          unless unrank t n q code == some p && book[code]? == some p &&
              !seen.contains code do throw <| IO.userError "inverse"
          seen := seen.insert code
      unless seen.size == book.size do throw <| IO.userError "missing"
      IO.println s!"{n},{i},{4^n},{seen.size},{4^n-seen.size},{book.size-seen.size}"

end Experiments.MJTotalStudy
