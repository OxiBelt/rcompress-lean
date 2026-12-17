import RCompress.Formats.Zlib.Preset.CutoffFamily

namespace Experiments.NAGenStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "suffix,type,identifier,agreement,maxCinfo,firstRaw,firstTotal"
  for n in [0,1,15,16,255,256,257,511,512,1023,1024,2047,2048,4095,4096,8191,
      8192,16383,16384,32767,32768,32769] do
    for seed in [:3] do
      let suffix := (List.range n).map fun i =>
        UInt8.ofNat (if seed == 0 then 0 else if seed == 1 then 99 else 73*i+i*i)
      let left := Preset.a suffix
      let right := Preset.z suffix
      let record := Preset.compare left right
      let accepted := (List.range 8).filter fun i => record.allows (2^(8+i)) 5 3
      unless record.sameId && record.equalSlots == min n 32768 &&
          accepted == (List.range 8).filter (fun i => decide (2^(8+i) ≤ n)) do
        throw <| IO.userError "class"
      let cost := record.first 32768 3
      let last := (accepted.getLast?.map toString).getD "na"
      IO.println s!"{n},{seed},{Adler.digest left},{record.equalSlots},{last},{cost.getD 0},{(cost.map (·+10)).getD 0}"

end Experiments.NAGenStudy
