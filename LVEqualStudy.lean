import RCompress.Formats.Brotli.Reference.SharpContext

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

open Boundary.Example

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "exclusive,dictionary,trimmed,payload,word,shortRejected"
  for cut in [false,true] do
    let f := mapped cut
    let raw := f.put
    let price := (trim f 0).put
    let out := outcome cut
    let stream := late cut
    let full := Shared.decompress s true raw out.length stream
    let same := Shared.decompress s false price out.length stream
    let short := Shared.decompress s true raw (out.length-1) stream
    unless full == some out && same == full && short.isNone &&
      raw.length == price.length+64 do throw <| IO.userError "mapped file"
    IO.println s!"{cut},{raw.length},{price.length},{stream.length},{out.length},{short.isNone}"
