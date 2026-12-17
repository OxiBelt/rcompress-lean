import RCompress.Formats.Brotli.Reference.ChangedPriority
import RCompress.Formats.Shared.Search.PreparedOutputs

namespace Experiments.LXResultsStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

open Brotli.Singleton Brotli.Singleton.Boundary Brotli.Singleton.Boundary.Example

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "scope,dictionary,addresses,base,selected,distance,bytes,output,shortRejected"
  let inputs := [("repeat",Example.data false,special,early),
    ("forced",Example.data true,wanted,late true),
    ("mapped",mapped true,wanted,late true),
    ("promoted",Context.trim (mapped true) 1,wanted,ordinaryWire)]
  for (name,f,out,expected) in inputs do
    let raw := f.put
    let some ix := readIndex fewer s true raw | throw <| IO.userError "parse"
    let some a := winner ix.prefixSize ix.books out | throw <| IO.userError "source"
    let some payloadBytes := ix.write out | throw <| IO.userError "absent"
    let short := Shared.decompress s true raw (out.length-1) payloadBytes
    unless payloadBytes == expected && Shared.decompress s true raw out.length payloadBytes == some out &&
        short.isNone do throw <| IO.userError "physical"
    let cap := Routing.mass a.base (sources s f)
    IO.println s!"{name},{raw.length},{cap},{a.base},{a.id},{address f a.id},{payloadBytes.length},{out.length},{short.isNone}"

end Experiments.LXResultsStudy
