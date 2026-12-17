import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Allocation.ImplicitCounterexample
import RCompress.Formats.Zstd.Catalogue.Allocation.NegotiatedFiles

namespace Experiments.NJBundleStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "configuration,source,attempts,emitted,insufficient,rejected"
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let es := [namedFile 65536 1 (List.replicate 8 33)]
  let some command := Dict.Echo.command 65536 7 | throw <| IO.userError "source"
  let files := [("valid",command),("default",twoLiterals++command),("empty",[]),
    ("truncated",command.dropLast),("partial",command++[0])]
  for (label,pool) in [("default",[0]),("one",[1]),("wide",[65537]),
      ("all",[0,1,65536]),("none",[]),("duplicate",[0,1,1]),("overflow",[0,2^32])] do
    for (name,xs) in files do
      let mut ok := 0
      let mut small := 0
      let mut other := 0
      for k in [0,1,6,7,8,11,12,13,100] do
        let result := Allocation.bundle cfg es pool k xs
        let needed := if name == "valid" then 7 else 12
        let enough := name == "valid" || (name == "default" && label != "default")
        let should := enough && ["default","one","wide","all"].contains label && needed ≤ k
        unless result.isSome == should do throw <| IO.userError "bundle gate"
        if let some (ds,ys) := result then
          unless decodeWith cfg ds k [ys] == decodeWith cfg es k [xs] do
            throw <| IO.userError "receiver file"
          ok := ok+1
        else if enough && k < needed && ["default","one","wide","all"].contains label then
          small := small+1
        else other := other+1
        for scope in [Scope.assigned,.strict] do
          unless (Allocation.bundle {cfg with scope} es pool k xs).isNone do
            throw <| IO.userError "unsupported distribution"
      IO.println s!"{label},{name},{ok+small+other},{ok},{small},{other}"

end Experiments.NJBundleStudy
