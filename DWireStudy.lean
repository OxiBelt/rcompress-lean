import RCompress.Experiments.TrainPatterns

open RCompress LZ Wire Deflate Deflate.Variant

namespace DWireStudy

def run (name : String) (ts : List Token) : IO Unit := do
  let suffix : Bytes := [77,12]
  let h : Bytes := [8]
  let k := (ts.map Token.size).sum
  let a := Dual.trial ts false
  let z := Dual.trial ts true
  let ordinary := Dual.original ts
  let old := pack ordinary
  let raw := Dual.encode ts
  let some (out,[]) := readStream .complete 32768 h k old | throw <| IO.userError "strict"
  let expect := if raw.length < old.length then none else some (out,suffix)
  let p := Dual.price ts false
  let q := Dual.price ts true
  let x := Dual.oldPrice ts
  unless Dual.estimate ts false == a.length && Dual.estimate ts true == z.length &&
      a.length ≤ ordinary.length && p ≤ x && min p q == (Learn.solve ts).length &&
      raw.length == min (pack a).length (pack z).length &&
      (raw == old) == (raw.length == old.length) &&
      Variant.receive .complete 32768 h k (raw++suffix) == some (out,suffix) &&
      readStream .complete 32768 h k (raw++suffix) == expect do
    throw <| IO.userError s!"profile {name}"
  let payload := Learn.mode ts
  let choice := a.length > z.length
  IO.println s!"{name},{ts.length},{count258 ts},{x},{p},{q},{a.length-3-p},{z.length-3-q},{payload},{decide choice},{ordinary.length},{min a.length z.length},{old.length},{raw.length}"

end DWireStudy

def main (args : List String) : IO Unit := do
  IO.println "case,tokens,n258,ordinary,normal_min,alt_min,normal_header,alt_header,payload_284,wire_284,strict_bits,min_bits,strict_bytes,out_bytes"
  for (name,ts) in Dual.Examples.grid do
    if !args.contains "--quick" || ["none-0","none-1","tail-1","tail-64","flat-80"].contains name then
      DWireStudy.run name ts
