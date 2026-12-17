import RCompress.Formats.Zlib.Preset.KeyTransfer

namespace Experiments.NDTransferStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "items,lists,keys,materialized,direct,nonInjectiveMisses"
  let options : Array (Option Bytes) := #[none,some [],some [1],some [2]]
  let read := fun x : Bytes => some (x.reverse++[41])
  let bad := fun (_ : Bytes) => some ([41]:Bytes)
  for n in [:8] do
    let mut distinct := 0
    let mut paid := 0
    let mut misses := 0
    for i in [:4^n] do
      let keys := (List.range n).map fun j => (options[i/(4^j)%4]?).getD none
      let selected := Catalogue.solve id keys
      let answer := Project.resolve read selected
      let ref := Catalogue.solve (fun x => x.bind read) keys
      unless answer == ref do throw <| IO.userError "transfer"
      if Project.resolve bad selected != Catalogue.solve (fun x => x.bind bad) keys then
        misses := misses+1
      if let .single _ := selected then paid := paid+1
      distinct := distinct+(keys.filterMap id).eraseDups.length
    IO.println s!"{n},{4^n},{distinct},{paid},{n*4^n},{misses}"

end Experiments.NDTransferStudy
