import RCompress.Formats.Shared.Compile
import RCompress.Formats.Brotli.Segmentation.DictionaryLanes

namespace Experiments.MDApplyStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  IO.println "base,words,ranks,entries,empty,produced,rejected"
  for n in [4:32] do
    let cap := d.capacity n
    let mut empty := 0
    let mut bytes := 0
    for i in [:cap] do
      let some original := d.get n i | throw <| IO.userError "slot"
      let fast := Lane.extract Lane.dispatch d n i
      unless fast == some original do throw <| IO.userError "byte"
      if original.isEmpty then empty := empty+1
      bytes := bytes+original.length
    for i in [cap,cap+1,cap+100] do
      unless (Lane.extract Lane.dispatch d n i).isNone do throw <| IO.userError "outside"
    IO.println s!"{n},{population d.words.depths n},{d.transforms.size},{cap},{empty},{bytes},3"

end Experiments.MDApplyStudy
