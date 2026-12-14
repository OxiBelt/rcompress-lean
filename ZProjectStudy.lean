import RCompress.Experiments.CompactSeries
import RCompress.Cost.ProjectionLimit

open RCompress Zstd Zstd.Compact

namespace ZProjectStudy

def valid : IO Unit := do
  IO.println "kind,four,samples,source,result,output"
  for (kind,four) in Cases.shapes do
    let mut count := 0
    let mut input := 0
    let mut compact := 0
    let mut output := 0
    for q in [0,1,2,3,63,127] do
      for n in [6,7,31,32,65] do
        for unused in [true,false] do
          let some (xs,ys,msg) := Cases.pair kind n q four unused | throw <| IO.userError "pair"
          let old := decode http msg.length xs
          unless project .numeric xs == some ys && project .numeric ys == some ys &&
              project .firstByte ys == some ys && decode http msg.length ys == some msg &&
              decodeWith .firstByte http msg.length xs == old &&
              old == (if q == 0 then none else some msg) &&
              decodeWith .numeric http msg.length xs == some msg &&
              (decodeWith .numeric http (msg.length-1) xs).isNone do
            throw <| IO.userError "policy"
          input := input+xs.length
          compact := compact+ys.length
          output := output+msg.length
          count := count+1
    IO.println s!"{kind},{four},{count},{input},{compact},{output}"

def altered : IO Unit := do
  let mut total := 0
  let mut syntaxOk := 0
  let mut decoded := 0
  for (kind,four) in Cases.shapes do
    let some (xs,_,_) := Cases.pair kind 6 1 four false | throw <| IO.userError "layout"
    let mut wires := (List.range xs.length).map (fun i => xs.take i)
    for i in [:xs.length] do
      for j in [:8] do wires := xs.modify i (· ^^^ (1 <<< UInt8.ofNat j))::wires
    for wire in wires do
      let framed := project .firstByte wire
      let ref := decode http 32 wire
      unless framed.bind (decode http 32) == ref &&
          (framed.isSome == (!wire.isEmpty && (readSeries (wire.length/8) wire).isSome)) do
        throw <| IO.userError "outcomes"
      if let some data := framed then
        unless project .firstByte data == some data && data.length ≤ wire.length do
          throw <| IO.userError "idempotence"
        syntaxOk := syntaxOk+1
      if ref.isSome then decoded := decoded+1
      total := total+1
  IO.println s!"{total} inputs, {syntaxOk} framed, {decoded} accepted"

end ZProjectStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then ZProjectStudy.altered else ZProjectStudy.valid
