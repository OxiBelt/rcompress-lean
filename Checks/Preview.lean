import Checks.Common

namespace Checks
open RCompress Zstd Zstd.Quotient

def previews : IO Unit := do
  let mut checked := 0
  for n in [1,2,3,5,32,127,128,129,2048] do
    let qs : List Sequence := (List.range n).map fun i =>
      ⟨(1777*i+1)%131072,2^(i%29),3+(2391*i+2)%131072⟩
    let some wire := Zstd.Seq.standard qs | throw <| IO.userError "unencodable sequence sample"
    let row := Zstd.Quotient.tally qs
    verify "whole section size" (sectionSize row == wire.length && row.count == n)
    verify "size range" (Zstd.Quotient.lower n ≤ wire.length && row.bits ≤ 77*n &&
      row.state.ll < 4 && row.state.ml < 3)
    checked := checked+n
  for n in [0,1,2,31,32,33,127,128,4095,4096,32511,32512,43690,131072] do
    verify "count header" ((Zstd.Seq.writeAmount n).length == amount n)
    for xs in [List.replicate n 1,(List.range n).map UInt8.ofNat] do
      verify "literal estimate" (literalSize xs == (Literals.store xs).length)
  let a := Preview.Tree.leaf (Group.greedy 1 1)
  let b := Preview.Tree.leaf (Estimate.source 64 128 8)
  let c := Preview.Tree.leaf (Group.greedy 128 16)
  let tree := Preview.Tree.pair (.pair a b) (.pair c b)
  for xs in [[],[42],Experiments.BlockSwitch.source,Experiments.PriceLoss.binary,
      List.replicate 1025 0,(List.range 256).map UInt8.ofNat,
      (List.range 257).map fun i => UInt8.ofNat (i/2%7)] do
    for cap in [0,1,2,3,7,8,16,17,128,131072] do
      let x := Preview.frame tree.plan cap xs
      let y := Preview.guardedFrame tree cap xs
      let z := Group.frame tree.plan.eager cap xs
      verify "screened portfolio" (x == z && y == z && Zstd.decode http xs.length z == some xs)
  let source := Experiments.MaxSequences.parser 43690
  let xs := Experiments.MaxSequences.source 43690
  verify "maximum priced count" (Preview.guardedFrame (.leaf source) 131072 xs ==
    Experiments.MaxSequences.frame true 43690)
  IO.println s!"checked {checked} state projections, count boundaries and guarded portfolio ties"

end Checks
