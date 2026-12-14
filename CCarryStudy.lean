import RCompress.Algorithms.DirectoryStream
import RCompress.Experiments.EntryMaximum
import RCompress.Experiments.DirectoryInputs
import RCompress.Formats.Brotli.Builtin

open RCompress Container Container.Access
namespace CCarryStudy

def bill (data : List Bytes) (n : Nat) : Nat × Nat := Id.run do
  let size := (data.map List.length).sum
  let mut pos := 0
  let mut fresh := 0
  let mut touched := Array.replicate size false
  for x in data.take n do
    let bound := min size (pos+38)
    fresh := fresh+bound-pos
    for i in [pos:bound] do touched := touched.setIfInBounds i true
    pos := pos+x.length
  return (fresh,touched.toList.count true)

def run (label : String) (xs : List Bytes) (k : Nat) : IO Unit := do
  let bs := xs.flatten
  let s := Region.entire bs.toArray
  let (result,reads) := Cache.run s k
  let direct := check s k
  let count := probes s k
  let (raw,distinct) := bill xs count
  unless result == direct && reads == distinct && reads ≤ s.count do
    throw <| IO.userError "union"
  if result.isSome then
    unless reads == (xs.map (fun x => min x.length 38)).sum do throw <| IO.userError "full"
  IO.println s!"{label},{bs.length},{k},{count},{result.isSome},{raw},{reads}"

def tests : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let mut controls := 0
  for word in [Examples.early 4,Examples.copiedWrong 4,Footer.Pairs.invalid,
      Store.complete {} [1,2,3],Builder.emit {} (Experiments.Box.annotated Examples.key)] do
    let policy : Policy := { key := some Examples.key }
    let mut xs := (List.range (word.length+1)).map (word.take ·)
    for j in [:word.length] do xs := word.modify j (· ^^^ 128)::xs
    for input in xs do
      let a := input.toArray
      for brief in [false,true] do
        for k in [0,1,3,55,56] do
          unless Cache.guard {} brief k a == quick {} brief k a &&
              Cache.decode policy std brief k a == extract policy std k input do
            throw <| IO.userError "archive"
          controls := controls+1
  IO.println s!"{controls} archive checks"

end CCarryStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← CCarryStudy.tests
  let tiny := Extreme.wire 1 Extreme.tiny
  let full := Extreme.wire 9 Extreme.full
  let padded := Extreme.wire 6 Extreme.tiny
  let layouts := [("tiny",List.replicate 256 tiny),("full",List.replicate 64 full),
    ("grouped",(List.replicate 64 [tiny,tiny,padded,tiny,full]).flatten),
    ("mixed",(List.replicate 64 [tiny,padded,full,padded]).flatten)]
  IO.println "case,region,credit,entries,complete,independent,carried"
  for (name,xs) in layouts do
    for k in [0,2^62,2^70] do CCarryStudy.run name xs k
