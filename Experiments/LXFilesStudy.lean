import RCompress.Formats.Shared.Search.DictionaryEncoder

namespace Experiments.LXFilesStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let a := List.replicate 255 (65:UInt8)
  let b := List.replicate 255 (66:UInt8)
  let core := List.replicate 31 (128:UInt8)
  let w : Words := ⟨List.replicate 27 0 ++ [1],core ++ List.replicate 31 97⟩
  let r : Recipes := ⟨[a,b],[⟨0,1,0⟩],[]⟩
  let f : Shared.File := ⟨[],[w],[r],[⟨0,0⟩],none⟩
  let target := a++core++b
  IO.println "groups,large,dictionary,target,payload,rejected"
  for k in [:9] do
    for large in [false,true] do
      let raw := f.writeWith (List.replicate k 128 ++ [0])
      let some ix := readIndex fewer s large raw | throw <| IO.userError "index"
      let some wire := writeFile fewer s large raw target | throw <| IO.userError "encode"
      unless ix.write target == some wire && Shared.decompress s large raw 541 wire == some target &&
        (Shared.decompress s large raw 540 wire).isNone do throw <| IO.userError "output"
      let bad := [(raw.dropLast,target),(raw++[0],target),(raw,[]),(raw,target++[0]),
        (raw,target.dropLast),(raw,target.reverse)]
      for (dict,x) in bad do
        unless (writeFile fewer s large dict x).isNone do throw <| IO.userError "negative"
      IO.println s!"{k+1},{large},{raw.length},{target.length},{wire.length},{bad.length}"

end Experiments.LXFilesStudy
