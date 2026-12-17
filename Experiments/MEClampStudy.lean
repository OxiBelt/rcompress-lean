import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Brotli.Segmentation.SinglePassCalls

namespace Experiments.MEClampStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

open Brotli.Singleton

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "kind,mode,length,tries,accepted"
  for every in [false,true] do
    for n in [2,3,4,7] do
      for x in [:256] do
        for y in [:256] do
          let xs := ([UInt8.ofNat x,UInt8.ofNat y,97,255,0,192,65] : Bytes).take n
          unless patch every xs == applyUnits .ferment every xs do
            throw <| IO.userError "terminal"
      IO.println s!"raw,{every},{n},65536,65536"
  let d := s.dict
  for n in [4:25] do
    let w := population d.words.depths n
    let mut count := 0
    for i in [:d.transforms.size] do
      let id := i*w+(17*i)%w
      let some out := d.get n id | throw <| IO.userError "static"
      if out.isEmpty then continue
      let compressed := Singleton.encode emptyFile n id out.length
      unless Lane.decompress mixed s out.length compressed == some out do
        throw <| IO.userError "wire"
      count := count+1
    IO.println s!"stream,both,{n},{d.transforms.size},{count}"

end Experiments.MEClampStudy
