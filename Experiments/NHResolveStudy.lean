import RCompress.Formats.Zstd.Catalogue.ResolutionSpec

namespace Experiments.NHResolveStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "default,explicit,request,selected,contentBytes"
  let cfg := Contract.mk 131072 .rfc .localUse (fun _ => none)
  for base in [none,some 0,some 13,some 32768] do
    let defaults : List Entry := match base with
      | none => []
      | some id => [⟨0,.raw id (List.replicate 8 99)⟩]
    for named in [false,true] do
      let es := defaults ++ if named then [⟨13,.raw 13 (List.replicate 11 42)⟩] else []
      let .ok t := Catalogue.compile cfg es | throw <| IO.userError "catalogue"
      for id in [0,1,13,32768,2^31,2^32-1] do
        let found := (Catalogue.lookup t id).map (fun d => (d.id,d.content.length))
        let expected := if id == 0 then some (base.getD 0,if base.isSome then 8 else 0)
          else if named && id == 13 then some (13,11) else none
        unless expected == found do throw <| IO.userError "default leakage"
        let source := (base.map toString).getD "absent"
        let code := (found.map (fun x => toString x.1)).getD "absent"
        let bytes := (found.map Prod.snd).getD 0
        IO.println s!"{source},{named},{id},{code},{bytes}"

end Experiments.NHResolveStudy
