import RCompress.Formats.Zstd.Catalogue.DefaultBinding

namespace Experiments.NHDefaultStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "embedded,slot,profile,assignedByte,sourceByte,allowed,chosen"
  let sample := fun id val => Source.formatted (Dict.make id (List.replicate 8 val))
  for id in [1,13,32767,32768,65535,65536,2^31-1,2^31,2^32-1] do
    let first := sample id 65
    for slot in [0,id,id+1] do
      for scope in [Scope.localUse,.assigned,.strict] do
        let profile := match scope with
          | .localUse => "local"
          | .assigned => "assigned"
          | .strict => "strict"
        let c := Contract.mk httpMax .inclusive scope (fun i => if i == id then some first else none)
        for val in [65,66] do
          let file := sample id val
          let selected := match Catalogue.compile c [⟨slot,file⟩] with
            | .ok t => chooseDictionary (installedPolicy c t) slot
            | .error _ => none
          let admitted := (slot == 0 || slot == id) && approval c id file
          unless selected.isSome == admitted do throw <| IO.userError "default profile"
          if let some d := selected then
            unless d.id == id && d.content == List.replicate 8 val do
              throw <| IO.userError "alias"
          IO.println s!"{id},{slot},{profile},65,{val},{admitted},{selected.isSome}"

end Experiments.NHDefaultStudy
