import RCompress.Experiments.AliasVector
open RCompress Deflate Deflate.Variant

namespace DStreamStudy

def run (label : String) (b : Dynamic.Books) : IO Unit := do
  let some header := Dynamic.write .complete b | throw <| IO.userError "header"
  let suffix : Bytes := [255,0,123]
  for wide in [false,true] do
    if !wide && ordinary b == 0 then continue
    for last in [false,true] do
      let mut pads := 0
      let mut count := 0
      let mut cuts := 0
      for n in [1:9] do
        let (wire,fill) := Variant.Examples.stream b header n wide last
        let expected := Variant.Examples.output n
        let k := expected.length
        let hit := Variant.receive .complete 1 [] k (wire++suffix)
        let old := readStream .complete 1 [] k (wire++suffix)
        let some (records,rest) := Variant.collect .complete k (wire++suffix)
          | throw <| IO.userError "admission"
        unless hit == some (expected,suffix) && rest == suffix && records.length == 4 &&
            (wide || last) == old.isNone && (old.isNone || old == hit) &&
            (Variant.receive .complete 0 [] k wire).isNone &&
            (Variant.receive .complete 1 [] (k-1) wire).isNone do throw <| IO.userError "read"
        for endPos in [:wire.length] do
          let shortened := wire.take endPos
          if (Variant.collect .complete k shortened).isSome then throw <| IO.userError "cut"
          cuts := cuts+1
        count := count+wire.length
        pads := pads ||| (1 <<< fill)
      unless pads == 255 do throw <| IO.userError "phases"
      IO.println s!"{label},{wide},{last},{count},{cuts},{pads}"

end DStreamStudy

def main : IO Unit := do
  IO.println "book,dynamic_alias,fixed_alias,bytes,cuts,padding_mask"
  for (key,b) in Variant.Examples.books do DStreamStudy.run key b
