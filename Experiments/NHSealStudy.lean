import RCompress.Formats.Zstd.Catalogue.ValidatedStore

namespace Experiments.NHSealStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "label,stores,selectable,forbidden,mutatedRejected"
  for id in [1,13,32767,32768,65535,65536,2^31-1,2^31,2^32-1] do
    let src := fun b => Source.raw id (List.replicate 8 b)
    let mut opened := 0
    let mut selected := 0
    let mut denied := 0
    let mut changed := 0
    for scope in [Scope.localUse,.assigned,.strict] do
      for val in [0,1,65,255] do
        let c := Contract.mk 8388608 .inclusive scope (fun _ => some (src val))
        let item := Entry.mk id (src val)
        match provision c [item] with
        | .ok s =>
          opened := opened+1
          if (s.select id).isOk then selected := selected+1
          if !(provision c [⟨id,src (val+1)⟩]).isOk then changed := changed+1
        | .error (.refused _) => denied := denied+1
        | .error _ => throw <| IO.userError "unexpected setup"
    unless opened == selected && opened+denied == 12 &&
        changed == (if Reserved id then 4 else 0) do throw <| IO.userError "sealed store"
    IO.println s!"{id},{opened},{selected},{denied},{changed}"

end Experiments.NHSealStudy
