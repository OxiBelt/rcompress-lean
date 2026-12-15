import RCompress.Formats.Deflate.JointWire

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FWireStudy

def test (id w : Nat) (h v : Bytes) : IO Unit := do
  let more : Bytes := [211,12,250]
  let mut calls := 0
  let mut total := 0
  let mut bytes := 0
  let mut pad := 0
  for c in [3,8,16,32768] do
    let r := Request.full h v 64 w c
    for x in r.solutions .span do
      let data := JointFixed.write x
      let amount := x.price.1
      unless data.length == (amount+7)/8 && inflateFixed h v.length data == some v &&
          readStream .complete 32768 h v.length (data++more) == some (v,more) &&
          x.replay Rebase.Buffer.prepend w c h [] == some v.reverse do
        throw <| IO.userError "stream"
      if h.isEmpty then
        unless inflate v.length data == some v && (inflate v.length (data++more)).isNone do
          throw <| IO.userError "strict"
      if !v.isEmpty && (inflateFixed h (v.length-1) data).isSome then
        throw <| IO.userError "credit"
      calls := calls+1
      total := total+amount
      bytes := bytes+data.length
      pad := pad+(8*data.length-amount)
  IO.println s!"{id},{w},{calls},{total},{bytes},{pad}"

end FWireStudy

def main : IO Unit := do
  IO.println "case,width,blocks,bits,bytes,pad_bits"
  let data : List (Bytes × Bytes) :=
    [([],[]),([],[0,143,144,255]),([],Joint.Standalone.bytes),
     ([],List.replicate 25 42),([3,5,7,9],[3,5,7,9,3,5,7,9,3,5,7,9]),
     ([],(List.range 48).map (fun i => UInt8.ofNat (i%7)))]
  for ((h,v),id) in data.zipIdx do
    for w in [1,2,3,4,8,16] do FWireStudy.test id w h v
