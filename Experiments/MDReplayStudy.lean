import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Brotli.Segmentation.JointExecution

namespace Experiments.MDReplayStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Singleton

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "shared,base,symbols,comparisons,accepted,flippedAccepted"
  for custom in [false,true] do
    let f := if custom then Shared.Search.Length.Saturated.file else emptyFile
    let d := if custom then Shared.Search.Length.Saturated.dict s else s.dict
    let raw := f.put
    let candidate := if custom then Lane.shared Lane.dispatch s false raw
      else Lane.decompress Lane.dispatch s
    let original := if custom then Shared.decompress s false raw else Brotli.decompress s
    for n in [4:25] do
      let w := population d.words.depths n
      let mut count := 0
      let mut ok := 0
      let mut altered := 0
      let ranks := if custom then [0,1,127,128,254] else [0,1,4,9,120]
      for rank in ranks do
        for i in [0,w-1] do
          let id := w*rank+i
          let some out := d.get n id | throw <| IO.userError "reference"
          if out.isEmpty then continue
          let bytes := Singleton.encode f n id out.length
          let flip := bytes.modify (bytes.length/2) (· ^^^ 1)
          for (k,target) in [(out.length,bytes),(out.length-1,bytes),
              (out.length,bytes.dropLast),(out.length,flip)] do
            let res := candidate k target
            unless res == original k target do throw <| IO.userError "refinement"
            if k == out.length && target == bytes then
              unless res == some out do throw <| IO.userError "known"
              ok := ok+1
            if target == flip && res.isSome then altered := altered+1
            count := count+1
      IO.println s!"{custom},{n},{ranks.length*2},{count},{ok},{altered}"

end Experiments.MDReplayStudy
