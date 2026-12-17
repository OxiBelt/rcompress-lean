import RCompress.Formats.Zlib.Preset.ChecksumGate

namespace Experiments.NDDigestStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "repeats,window,bytes,trials,live,accepted,missing,checks"
  for n in [1,2,3,7,16,31,64,128] do
    let ts := List.replicate n (Token.copy 3 3)
    let x := (List.replicate n ([1,2,1]:Bytes)).flatten
    let ys : List Bytes := [[1,2,1],[2,0,2],[],[1],[7,8,9],[0,1,2,1]]
    for w in [1,2,3,256,512,1024,32768] do
      let mut good := 0
      let mut hits := 0
      let mut total := 0
      for h in ys do
        for k in [0,x.length-1,x.length,x.length+1] do
          let value := digestOnly w k ts h
          let raw := Deflate.Live.expand Tape.splitEngine w h k ts
          unless value == raw.map Adler.digest do throw <| IO.userError "digest"
          if raw.isSome then good := good+1
          for tag in [Adler.digest x,0,1] do
            let task := Project.Task.mk ts (Wire.big 4 tag)
            let pass := Project.passes task w k h
            unless pass == (raw.map Adler.digest == some tag) do throw <| IO.userError "gate"
            if pass then hits := hits+1
            total := total+1
      IO.println s!"{n},{w},{x.length},{ys.length*4},{good},{hits},{ys.length*4-good},{total}"

end Experiments.NDDigestStudy
