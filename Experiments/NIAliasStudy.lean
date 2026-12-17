import RCompress.Formats.Zstd.Catalogue.Relabel.ShortestField
import RCompress.Formats.Zstd.Dict.DictFlat
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice

namespace Experiments.NIAliasStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "oldSlot,newSlot,type,resolvedID,widthOld,widthNew"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let data : Bytes := [65,66,67,68,69,70,71,72]
  for a in [0,1,255,256,65535,65536,2^32-1] do
    let source := Dict.make (max 1 a) data
    for (name,src) in [("raw",Source.raw a data),("formatted",.formatted source)] do
      let .ok prior := provision c [⟨a,src⟩] | throw <| IO.userError "old"
      for b in [0,1,13,255,256,65535,65536,2^32-1] do
        let entry := Relabel.assign b src
        let .ok next := provision c [entry] | throw <| IO.userError "new"
        let .ok d := next.select b | throw <| IO.userError "prepared"
        unless compatible prior.settings next.settings a b && entry.slot == b &&
            d.content == data && (b != 0 || src == entry.src) do
          throw <| IO.userError "incompatible"
        IO.println s!"{a},{b},{name},{d.id},{Relabel.charge a},{Relabel.charge b}"

end Experiments.NIAliasStudy
