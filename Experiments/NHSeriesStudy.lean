import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.RegistrySeries

namespace Experiments.NHSeriesStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "first,second,wire,splits,fullCredit,shortCredit,missingSource"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let rows : List Entry := [⟨13,.raw 13 (List.replicate 8 23)⟩,
    ⟨43013,.raw 43013 (List.replicate 8 33)⟩,⟨2^31,.raw (2^31) (List.replicate 8 55)⟩]
  let a : Bytes := [12,14,15,16,19]
  let b : Bytes := List.replicate 13 42
  let skipped := Wire.little 4 0x184d2a5f ++ Wire.little 4 3 ++ [0,255,1]
  for first in [0,13,15,43013,2^31] do
    for second in [0,13,15,43013,2^31] do
      let frame := fun id xs => Dict.frame id [selectBlock true xs] true xs
      let wire := frame first a ++ skipped ++ frame second b
      let absent := first == 15 || second == 15
      let mut passed := 0
      for i in [0:wire.length+1] do
        let parts := [[],wire.take i,[],wire.drop i,[]]
        let full := decodeWith c rows 18 parts
        let short := decodeWith c rows 17 parts
        unless full == (if absent then none else some (a++b)) && short.isNone do
          throw <| IO.userError "series mapping"
        if full.isSome then passed := passed+1
      IO.println s!"{first},{second},{wire.length},{wire.length+1},{passed},0,{absent}"

end Experiments.NHSeriesStudy
