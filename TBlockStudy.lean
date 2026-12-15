import RCompress.Formats.Container.TileBlockCodec

open RCompress RCompress.Container Tiles
namespace TBlockStudy

def test (cap : Nat) : IO Unit := do
  let tail : Wire.Bits := [true,false,true,true,false]
  let mut cases := 0
  let mut groups := 0
  let mut bits := 0
  let mut cuts := 0
  let samples := (List.range 11).flatMap words ++
    [List.replicate 257 none,List.replicate 68 (some false),List.replicate 68 (some true),
    (List.range 144).map fun i => if i%5 < 2 then some (i%2 == 0) else none]
  for ts in samples do
    let gs := Blocks.pack cap ts
    let word := Blocks.emit Blocks.fixed cap gs
    let got := Blocks.read Blocks.fixed cap gs.length (word++tail)
    unless got == some (gs,tail) && gs.flatten == ts &&
        word.length == gs.length*Blocks.Range.bits 1 cap do throw <| IO.userError "layout"
    if word != [] then
      unless (Blocks.read Blocks.fixed cap gs.length word.dropLast).isNone do
        throw <| IO.userError "short"
      cuts := cuts+1
    cases := cases+1
    groups := groups+gs.length
    bits := bits+word.length
  let k := Blocks.Range.bits 1 cap
  let states := Blocks.Range.cardinal 1 cap
  let mut probes := 0
  for i in [0,1,states-1,states,2^k-1] do
    if i ≥ 2^k then continue
    let accepted := Blocks.Range.read 1 cap (Wire.low k i)
    unless accepted.isSome == (i < states) do throw <| IO.userError "hole"
    probes := probes+1
  IO.println s!"{cap},{k},{cases},{groups},{bits},{cuts},{probes}"

end TBlockStudy

def main : IO Unit := do
  IO.println "cap,slot_bits,inputs,groups,rank_bits,truncated,interval_probes"
  for k in [4,5,6,7,8,11,14,16,22,32,48,64,96,100,101,102,103] do TBlockStudy.test k
