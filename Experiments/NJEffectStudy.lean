import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Allocation.CompatibleManifest

namespace Experiments.NJEffectStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "default,usesZero,frames,eligible,blockedZero,decodedBytes"
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  for explicit in [false,true] do
    let es := (if explicit then [Entry.mk 0 (.raw 0 (List.replicate 8 99))] else []) ++
      [Entry.mk 13 (.raw 13 (List.replicate 8 7)),Entry.mk 65536 (.raw 65536 (List.replicate 8 9))]
    let .ok a := provision cfg es | throw <| IO.userError "send"
    let ids := es.map Entry.slot
    for uses in [false,true] do
      for m in [1,2,3,7,16,64] do
        let requests := List.replicate m 65536 ++ [13] ++ (if uses then [0] else [])
        let files := requests.map fun id =>
          let x := [id.toUInt8,7]
          Dict.frame id [selectBlock true x] false x
        let some fs := readSeries requests.length files.flatten | throw <| IO.userError "parse"
        let pool := [0,1,255,256,65536]
        let f := allocate fs ids pool
        let .ok b := provision cfg (shifted f es) | throw <| IO.userError "receive"
        let allowed := (fs.filter (eligible a.settings b.settings f)).length
        let some out := Zstd.decode a.settings (2*fs.length) files.flatten
          | throw <| IO.userError "input rejected"
        let locked := !(usable fs ids pool).contains 0
        unless allowed == fs.length && locked == (uses && !explicit) do
          throw <| IO.userError "selection"
        IO.println s!"{explicit},{uses},{fs.length},{allowed},{locked},{out.length}"

end Experiments.NJEffectStudy
