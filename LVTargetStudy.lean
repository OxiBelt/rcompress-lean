import RCompress.Formats.Brotli.Reference.UniqueLastWord

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  let a := dict false
  let b := dict true
  IO.println "binding,samples,found,otherLengths,firstTarget"
  let ds := List.replicate 63 a ++ [b]
  for i in [:64] do
    let mut count := 0
    let mut found := 0
    let mut first := 0
    for j in [0,1,32766,32767,254*32768,fullCapacity-2,fullCapacity-1] do
      let addr := i*fullCapacity+j
      let answer := lookup 4 ds addr
      unless answer.isSome && (answer == some wanted) == (addr == finalID) do
        throw <| IO.userError "last"
      if answer == some wanted then
        found := found+1
        first := addr
      count := count+1
    for n in [5:32] do
      unless Routing.mass n ds == 0 do throw <| IO.userError "length"
    IO.println s!"{i},{count},{found},27,{first}"
