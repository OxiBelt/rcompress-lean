import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice
import RCompress.Formats.Zstd.Catalogue.Relabel.RewriteVectors

namespace Experiments.NITrailStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "oldID,newID,length,oldBytes,newBytes,oldDictionary,newDictionary,oldFrame,newFrame,output"
  let hex := fun xs : Bytes =>
    let digits := "0123456789abcdef".toList.toArray
    String.ofList (xs.flatMap fun x =>
      [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let data : Bytes := [15,92,65,35,89,79,32,38,46,26,43,38,32,79,50,28]
  for i in [1,256,65536,2^32-1] do
    let old := namedFile i 7 data
    let .formatted d := old.src | throw <| IO.userError "file"
    let .ok a := provision cfg [old] | throw <| IO.userError "source"
    for j in [0,1,255,256,65535,65536,2^32-1] do
      let target := Relabel.assign j old.src
      let .formatted e := target.src | throw <| IO.userError "new file"
      let .ok b := provision cfg [target] | throw <| IO.userError "new"
      for n in [3,17,127] do
        let some wire := Dict.Echo.command i n | throw <| IO.userError "command"
        let some ys := Relabel.rewrite a.settings b.settings (fun _ => j) wire
          | throw <| IO.userError "rewrite"
        let expected := Dict.Echo.target data 7 n
        unless (a.file n [wire]).toOption == some expected &&
            (b.file n (ys.map (fun x => [x]))).toOption == some expected &&
            wire.length+Relabel.charge j == ys.length+Relabel.charge i &&
            (j != 0 || d == e) do throw <| IO.userError "external record"
        IO.println s!"{i},{j},{n},{wire.length},{ys.length},{hex d},{hex e},{hex wire},{hex ys},{hex expected}"

end Experiments.NITrailStudy
