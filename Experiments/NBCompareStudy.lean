import RCompress.Formats.Zlib.Preset.PairDecision

namespace Experiments.NBCompareStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "kind,span,tag,cases,accepted,rejected"
  for n in [0,1,15,16,17,255,256,257,511,512,1024,2048,4095,4096,8192,16383,16384,32767,32768] do
    let t := List.replicate n (5:UInt8)
    let a := Preset.a t
    for (b,kind) in [a,Preset.z t,[3,0,2]++t].zipIdx do
      let code := Signature.tag a b
      let p := Preset.compare a b
      let mut cases := 0
      let mut yes := 0
      for i in [:8] do
        let h : Zlib.Header := ⟨i,0,true,(31-(256*(16*i+8)+32)%31)%31⟩
        for len in [:7] do
          for k in [:5] do
            let x := matchesQuery code h len k
            unless x == p.allows h.window len k && code < 11 do throw <| IO.userError "tag"
            if x then yes := yes+1
            cases := cases+1
      IO.println s!"{kind},{n},{code},{cases},{yes},{cases-yes}"

end Experiments.NBCompareStudy
