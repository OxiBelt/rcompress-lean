import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.PreparedStream

namespace Experiments.MGDecodeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let f := Shared.Search.Length.Saturated.file
  let bytes : Bytes := [0,1,127,129,200,248,255]
  let choices := [f.put,f.put.dropLast,0::f.put,[],Brotli.Singleton.emptyFile.put]
  IO.println "layout,largeDict,dict,valid,cases,success"
  for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
    for large in [false,true] do
      for (raw,i) in choices.zipIdx do
        let record := Installed.parse m 2 s large raw
        unless record.isSome == (Shared.File.read large raw).isSome do
          throw <| IO.userError "file"
        let mut cases := 0
        let mut ok := 0
        for w in [Window.mk 10 false,⟨24,false⟩,⟨10,true⟩,⟨25,true⟩,⟨62,true⟩] do
          let wire := Shared.windowStore w bytes
          for input in [wire,wire.dropLast,wire++[0],[]] do
            for limit in [bytes.length-1,bytes.length] do
              let ans := record.bind (fun p => p.inflate s.context true limit input)
              unless ans == Shared.decompress s large raw limit input do
                throw <| IO.userError "installed"
              if raw == f.put && input == wire && limit == bytes.length && ans != some bytes then
                throw <| IO.userError "stored"
              if ans.isSome then ok := ok+1
              cases := cases+1
        IO.println s!"{key},{large},{i},{record.isSome},{cases},{ok}"

end Experiments.MGDecodeStudy
