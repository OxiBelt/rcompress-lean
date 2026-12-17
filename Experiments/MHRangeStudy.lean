import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.InspectionRange

namespace Experiments.MHRangeStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

open RCompress.Shared.Masks.Inspect

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "names,length,bindings,minSaved,maxSaved,observations,attainedLow,attainedHigh"
  for names in [1,3,16,64] do
    for n in [0,1,2,15,255] do
      let bs := (List.range 64).map fun i => Binding.mk 0 (UInt8.ofNat (i%names))
      let mut cheapest := 0
      let mut dearest := 0
      let mut lo := 0
      let mut hi := 0
      for last in [:n+1] do
        let ts := ((List.range n).map fun i =>
          Transform.mk [] (if i == last then .all .ferment else .first .ferment) []).toArray
        let l : Masks.Library := ⟨s,#[],Array.replicate names ts⟩
        let seen := Inspect.marks l bs
        lo := forecast l bs seen (low l)
        hi := forecast l bs seen (high l)
        let actual := Inspect.saved (tests l) (bs.map l.index)
        unless lo ≤ actual && actual ≤ hi && actual == forecast l bs seen (tests l) do
          throw <| IO.userError "bound"
        if actual == lo then cheapest := cheapest+1
        if actual == hi then dearest := dearest+1
      unless cheapest > 0 && dearest > 0 do throw <| IO.userError "attainment"
      IO.println s!"{names},{n},{bs.length},{lo},{hi},{n+1},{cheapest},{dearest}"

end Experiments.MHRangeStudy
