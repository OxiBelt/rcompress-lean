import RCompress.Formats.Zlib.Preset.CachedAgreement

namespace Experiments.NBChunkStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "common,before,cap,full,after,uncappedTouches,cappedTouches,saved"
  for n in [0,1,15,16,17,255,256,511,512,1024,2048,4095,4096,8192,16384,32767,32768] do
    let t := List.replicate n (97:UInt8)
    let a := freeze (Preset.a t)
    let b := freeze (Preset.z t)
    let full := Signature.pair a b
    for i in [:11] do
      let j := limitPair i a b
      let cap := Signature.cap i
      let cost := min (n+1) cap
      let old := min (n+1) 32768
      unless j == min i full && cap ≤ 32768 && j ≤ i do throw <| IO.userError "clipping"
      IO.println s!"{n},{i},{cap},{full},{j},{old},{cost},{old-cost}"

end Experiments.NBChunkStudy
