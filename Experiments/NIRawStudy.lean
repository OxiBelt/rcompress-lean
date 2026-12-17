import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice
import RCompress.Formats.Zstd.Catalogue.Relabel.TrustedInput

namespace Experiments.NIRawStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "old,new,length,headerBytes,keptBytes,saved,fastAcceptsMissingBody,checkedAcceptsMissingBody"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let data : Bytes := [1,2,3,4,5,6,7,8]
  for id in [1,65535,65536,2^32-1] do
    let source := Entry.mk id (.raw id data)
    let .ok a := provision c [source] | throw <| IO.userError "source"
    for dst in [0,1,255] do
      let .ok b := provision c [Relabel.assign dst source.src] | throw <| IO.userError "target"
      let prefixBytes := (Dict.frameHeader id true).bytes
      let fast := trusted a.settings b.settings dst
      let safe := Relabel.checked a.settings b.settings 65536 dst
      for n in [0,1,2,3,31,256,4096,32768] do
        let xs := (List.range n).map (fun i => (53*i+127).toUInt8)
        let file := Dict.frame id [selectBlock true xs] true xs
        let some output := fast file | throw <| IO.userError "trusted"
        unless safe file == some output && (fast prefixBytes).isSome && (safe prefixBytes).isNone do
          throw <| IO.userError "trust precondition"
        IO.println s!"{id},{dst},{n},{prefixBytes.length},{file.length-prefixBytes.length},{file.length-output.length},{(fast prefixBytes).isSome},{(safe prefixBytes).isSome}"

end Experiments.NIRawStudy
