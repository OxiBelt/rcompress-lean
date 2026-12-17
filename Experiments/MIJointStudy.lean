import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Segmentation.StoredMasks
import RCompress.Formats.Brotli.Snapshots.PairCensus

namespace Experiments.MIJointStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "length,words,pairs,worstBits,observed,observedBits,allStarts,full64,worstPacked,observedRanks,maskBank"
  for n in [4:32] do
    let w := s.dict.words
    let count := population w.depths n
    let v := Snapshots.fast n
    let width := Snapshots.bits v.a
    let mut values : Std.HashSet Nat := ∅
    let mut plain := 0
    for i in [:count] do
      let xs := w.fetch n i
      let p := Snapshots.observe (0,0) xs
      let index := Wire.value (p.1++p.2)
      unless Snapshots.accepts n (0,0) p && index == (Tile.snapshot .flat xs).toNat do
        throw <| IO.userError "pair"
      if index+1 == 2^(2*n) then plain := plain+1
      values := values.insert index
    let rank := Snapshots.bits values.size
    unless values.size ≤ v.a do throw <| IO.userError "population"
    IO.println s!"{n},{count},{v.a},{width},{values.size},{rank},{plain},{8*count},{(width*count+7)/8},{(rank*count+7)/8},{8*values.size}"

end Experiments.MIJointStudy
