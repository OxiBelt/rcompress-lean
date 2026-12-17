import RCompress.Formats.Zstd.Catalogue.ValidatedStore
import RCompress.Formats.Zstd.Dict.DictRequest
import RCompress.Formats.Zstd.Catalogue.Relabel.SourceEffect

namespace Experiments.NISourceStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "from,to,spelling,ruleChange,bytes,canRelabel"
  let data : Bytes := [1,2,3,4,5,6,7,8,9]
  let a := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  for id in [1,255,256,65535,65536,2^32-1] do
    let .ok left := provision a [⟨id,.formatted (Dict.make id data)⟩]
      | throw <| IO.userError "left"
    for dst in [0,1,13,65536] do
      let target := max 1 dst
      let options : List (String × Source × Bool) :=
        [("compact",.formatted (Dict.make target data),true),
         ("standard",.formatted ((Dict.simple target data).emit Dict.standard.spell),true),
         ("repeats",.formatted ((Dict.Echo.context target 1 data).emit Dict.compact),false),
         ("content",.formatted (Dict.make target data.reverse),false),
         ("raw",.raw dst data,false)]
      for (name,src,matchExpected) in options do
        let length := match src with
          | .raw _ x | .formatted x => x.length
        for swap in [false,true] do
          let p := {a with rule := if swap then WindowRule.rfc else .inclusive}
          let .ok right := provision p [⟨dst,src⟩] | throw <| IO.userError "right"
          let same := compatible left.settings right.settings id dst
          unless same == (matchExpected && !swap) do throw <| IO.userError "wrong effect"
          IO.println s!"{id},{dst},{name},{swap},{length},{same}"

end Experiments.NISourceStudy
