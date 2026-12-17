import RCompress.Formats.Zlib.Preset.BoundedCopy

namespace Experiments.NAStepStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "distance,blocks,kind,bytes,history,trimmed,tails,ok"
  let history := (List.range 32768).map fun i => UInt8.ofNat ((i*31+i/257)%251)
  for d in [1,2,16,17,255,256,257,4096,4097,16384,32768] do
    let ts := [Token.copy d 3]
    let out := periodic history d 3
    let final := Deflate.fixedBlock true ts
    let emptyFixed := Deflate.fixedBlock false []
    let emptyStored := Wire.unpack (Deflate.storedBlock false [])
    for (code,name,blocks) in [(final,"fixed",1),(emptyFixed++final,"emptyFixed",2),
        (emptyStored++final,"emptyStored",2),(Deflate.denseBlock true ts,"dynamic",1)] do
      let raw := Wire.pack code
      let cut := Preset.reach 32768 raw.length
      let h := retain cut history
      let suffix : Bytes := [1,2,3,4,5]
      for rule in [Deflate.Dynamic.Rule.complete,.canonical] do
        unless Deflate.readStream rule 32768 h 3 (raw++suffix) == some (out,suffix) &&
            Deflate.readStream rule 32768 history 3 (raw++suffix) == some (out,suffix) do
          throw <| IO.userError "trim"
      IO.println s!"{d},{blocks},{name},{raw.length},{history.length},{h.length},{suffix.length},{2}"

end Experiments.NAStepStudy
