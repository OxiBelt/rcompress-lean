import RCompress.Formats.Brotli.Reference.MaximumHit

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Peak

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let word := output s
  IO.println "prefix,distance,dictionary,payload,checked"
  for n in [0,1,127,128,16383,16384] do
    let f := Peak.file (List.replicate n 0)
    let raw := f.put
    let payload := encode f 24 16 word.length
    unless Shared.decompress s true raw 24 payload == some word &&
      Shared.decompress s true raw 23 payload == none do throw <| IO.userError "prefix"
    IO.println s!"{n},{address f 16},{raw.length},{payload.length},decode"
  let d := 2^62+1
  let payload := (choose d).write 24 word.length
  unless payload == Peak.last do throw <| IO.userError "peak"
  IO.println s!"{maxPrefix true},{d},-,{payload.length},wire"
