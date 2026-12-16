import RCompress.Formats.Brotli.Reference.OrdinaryChoice

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  let tests := [1,4,16,17,48,49,111,112,113,144,145,67108860,67108861] ++
    (List.range 25).flatMap (fun j => [2^(j+5)+79,2^(j+5)+80,2^(j+5)+81]) ++
    List.range' 536870993 8
  IO.println "distance,postfix,direct,symbol,extraBits,extraValue,fee"
  for d in tests do
    let (c,i) := Singleton.ordinary d
    let p := params false c
    let k := fee false c i
    unless p.resolve {} i.code i.extra == d && i.extra < 2^p.bits i.code &&
        decide (p.allowed i.code) && k ≤ 34 && d ≤ regular k do throw <| IO.userError "selection"
    IO.println s!"{d},{c.1.val},{p.direct},{i.code},{p.bits i.code},{i.extra},{k}"
