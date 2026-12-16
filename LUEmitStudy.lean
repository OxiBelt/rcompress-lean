import RCompress.Formats.Brotli.Reference.SharedStream

import RCompress.Experiments.Shared

open RCompress Brotli Brotli.Encode Brotli.Singleton

open Shared

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  IO.println "dictionary,base,id,output,bytes,prior,short"
  for (file,j) in [Experiments.SharedVectors.custom,Experiments.SharedVectors.builtins].zipIdx do
    let src := file.compile s
    let some ds := src.order 0 | throw <| IO.userError "context"
    for n in [4:32] do
      let size := Routing.mass n ds
      if size == 0 then continue
      for id in [0,1,4,5,8,size/2,size-1] do
        let some out := lookup n ds id | continue
        if out.isEmpty then continue
        let raw := Singleton.encode file n id out.length
        let old := One.emit out.length (address file id) n
        let short := Shared.decompress s true file.put (out.length-1) raw
        unless Shared.decompress s false file.put out.length raw == some out && short.isNone &&
            raw.length ≤ old.length do throw <| IO.userError "static"
        IO.println s!"{j},{n},{id},{out.length},{raw.length},{old.length},{short.isSome}"
