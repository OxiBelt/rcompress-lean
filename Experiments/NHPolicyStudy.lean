import RCompress.Formats.Zstd.Catalogue.InstalledPolicy

namespace Experiments.NHPolicyStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "profile,slot,request,acknowledged,supplied,returned"
  for scope in [Scope.localUse,.assigned,.strict] do
    let profile := match scope with
      | .localUse => "local"
      | .assigned => "assigned"
      | .strict => "strict"
    let source := fun i => Source.raw i [1,2,3,4,5,6,7,8]
    let cfg := Contract.mk httpMax .inclusive scope (fun i => if i == 13 then some (source i) else none)
    for slot in [0,13,32767,32768,2^31-1,2^31] do
      let e := Entry.mk slot (source slot)
      let es := if approval cfg slot e.src then [e] else []
      let .ok t := Catalogue.compile cfg es | throw <| IO.userError "provision"
      let p := installedPolicy cfg t
      for id in [0,1,13,32767,32768,65535,2^31-1,2^31,2^32-1] do
        let a := chooseDictionary p id
        let b := Catalogue.lookup t id
        let result := fun (d : Dictionary) => (d.id,d.content)
        unless a.map result == b.map result && a.isSome == (id == 0 || t.contains id) do
          throw <| IO.userError "policy"
        IO.println s!"{profile},{slot},{id},{permittedId p id},{t.contains id},{a.isSome}"

end Experiments.NHPolicyStudy
