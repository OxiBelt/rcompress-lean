import RCompress.Formats.Zlib.Preset.ProjectedKeys

namespace Experiments.NDClassStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "history,distance,length,candidates,accepted,keys,outputs,duplicateOutputs"
  let hists := (List.range 256).map fun x => (List.range 8).map fun j =>
    if x.testBit j then (1:UInt8) else 2
  for d in [1,2,3,4,5,8] do
    for n in [3,4,8,17,64,258] do
      let ts := [Token.copy d n]
      let x := periodic (hists[21]?.getD []) d n
      let t := Project.Task.mk ts (Wire.big 4 (Adler.digest x))
      let hits := hists.filter fun h => Project.passes t 8 n h
      let ys := hits.filterMap fun h => Deflate.Live.expand Tape.splitEngine 8 h n ts
      let keys := (hits.map (Project.key t)).eraseDups
      let restored := keys.filterMap (Project.restore t 8 n)
      unless restored == ys.eraseDups && keys.length == restored.length &&
          hits.length == ys.length do throw <| IO.userError "image"
      IO.println s!"{8},{d},{n},{hists.length},{hits.length},{keys.length},{restored.length},{hits.length-keys.length}"

end Experiments.NDClassStudy
