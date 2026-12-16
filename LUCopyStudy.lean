import RCompress.Formats.Brotli.Reference.DictionaryBlock

import RCompress.Experiments.Shared

open RCompress Brotli Brotli.Encode Brotli.Singleton

open Shared

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  let f := Experiments.SharedVectors.custom
  let src := f.compile s
  let some ds := src.order 0 | throw <| IO.userError "order"
  IO.println "id,address,base,output,payloadBits,actual,shortRejected"
  for id in [:48] do
    let some out := lookup 4 ds id | throw <| IO.userError "lookup"
    if out.isEmpty then continue
    let d := address f id
    let c := Singleton.choose d
    let e := environment s.context src c.window
    let raw := c.payload 4
    let some (h,rest) := compressed e {} out.length (raw++[true,false])
      | throw <| IO.userError "body"
    let short := (compressed e {} (out.length-1) raw).isNone
    unless h.bytes.toList == out && rest == [true,false] && short do
      throw <| IO.userError "output"
    IO.println s!"{id},{d},4,{out.length},{raw.length},{h.bytes.size},{short}"
