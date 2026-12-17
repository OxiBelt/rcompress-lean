import RCompress.Formats.Zstd.Dict.DictFlat
import RCompress.Formats.Zstd.Catalogue.Allocation.ReceiverManifest

namespace Experiments.NJManifestStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "entries,sourceType,offered,representable,installed,selected"
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  for n in [1,2,3,4,7,8,15,16,31] do
    for name in ["raw","formatted","alternating"] do
      let es := (List.range n).map fun i =>
        let id := i+65536
        let xs := List.replicate 8 (i%251).toUInt8
        let src := if name == "raw" || (name == "alternating" && i%2 == 0)
          then Source.raw id xs else Source.formatted (Dict.make id xs)
        Entry.mk id src
      let ids := es.map Entry.slot
      let .ok old := provision cfg es | throw <| IO.userError "initial"
      for pool in [List.range n, (List.range (n+3)).map (fun i => 2^32-1-i)] do
        let f := allocate [] ids pool
        let new := shifted f es
        let .ok store := provision cfg new | throw <| IO.userError "receiver"
        let mut selected := 0
        for i in ids do
          unless compatible old.settings store.settings i (f i) do
            throw <| IO.userError "effect"
          selected := selected+1
        unless store.book.size == es.length do throw <| IO.userError "map"
        IO.println s!"{n},{name},{pool.length},{pool.all (· < 2^32)},{store.book.size},{selected}"

end Experiments.NJManifestStudy
