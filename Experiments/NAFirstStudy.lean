import RCompress.Formats.Zlib.Preset.EarliestSeparator

namespace Experiments.NAFirstStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "window,credit,common,idEqual,firstRaw,firstTotal,checks"
  for info in [:8] do
    let w := 2^(8+info)
    for i in [0,1,15,16,255,256,511,512,1023,2047,4095,4096,8191,16383,32767,32768] do
      let suffix : Bytes := List.replicate i 99
      let a := [1,2,1]++suffix
      for b in [[2,0,2]++suffix,[]] do
        let test := Preset.compare a b
        for k in [0,2,3] do
          let x := test.first w k
          let allowed := (List.range 9).find? fun budget => !test.allows w budget k
          unless x == allowed do throw <| IO.userError "earliest"
          IO.println s!"{w},{k},{i},{test.sameId},{x.getD 0},{(x.map (·+10)).getD 0},{9}"

end Experiments.NAFirstStudy
