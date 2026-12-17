import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.InspectionBill

namespace Experiments.MHInspectStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "groups,bindings,activeAt,unique,privateTests,indexedTests,saved"
  for width in [1,2,8,32,64] do
    for first in [0,1,127,254,255] do
      let ts := ((List.range 255).map fun i =>
        Transform.mk [] (if i == first then .all .ferment else .first .ferment) []).toArray
      let l : Masks.Library := ⟨s,#[],Array.replicate width ts⟩
      for n in [0,1,8,64] do
        let bs := (List.range n).map fun i => Binding.mk 0 (UInt8.ofNat (i%width))
        let ids := bs.map l.index
        let direct := (ids.map (Inspect.tests l)).sum
        let paid := Inspect.paid (Inspect.tests l) ids l.arity
        let dups := Inspect.saved (Inspect.tests l) ids
        let expect := min 255 (first+1)
        unless direct == n*expect && paid == min width n*expect && paid+dups == direct do
          throw <| IO.userError "checks"
        unless (Inspect.run ts.toList).1 == ts.any fullWord do throw <| IO.userError "predicate"
        IO.println s!"{width},{n},{first},{ids.eraseDups.length},{direct},{paid},{dups}"

end Experiments.MHInspectStudy
