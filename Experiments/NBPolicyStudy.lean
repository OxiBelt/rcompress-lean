import RCompress.Formats.Zlib.Preset.ConsensusScope

namespace Experiments.NBPolicyStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "common,group,entries,code,active,rawBytes,representativeBytes,linearCheck"
  for n in [0,1,16,255,256,257,511,512,1024,4095,4096,8192,16384,32767,32768] do
    let t := List.replicate n (65:UInt8)
    let d := Preset.a t
    let z := Preset.z t
    for (xs,kind) in [[d],[z],[z,d,d],[d,d,z],[[0],z,d]].zipIdx do
      let out := Signature.compile d xs
      let ref := Signature.cache (Group.scan d xs)
      unless out == ref && out.sample == freeze d && out.code ≤ 10 do
        throw <| IO.userError "compiler"
      let total := ((d::xs).map List.length).sum
      let maxInfo := (List.range 8).countP fun i => decide (i+3 ≤ out.code)
      IO.println s!"{n},{kind},{xs.length+1},{out.code},{maxInfo},{total},{out.sample.recent.length},{out == ref}"

end Experiments.NBPolicyStudy
