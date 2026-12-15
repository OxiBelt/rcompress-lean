import RCompress.Cost.CurveRanks
import RCompress.Experiments.SharpColumn

open RCompress Deflate Deflate.Describe Deflate.Describe.Number.Cache

namespace DZRankStudy

def check (i : Nat) : IO Unit := do
  let item := recover i
  unless i < count && i < 2^40 && item.index == i do throw <| IO.userError "index"

def verify (m : Nat) : IO Unit := do
  let sub := Stair.Bands.stride m
  let extent := Stair.Bands.starts m
  let first := Stair.Bands.offset m
  let next := Stair.Bands.offset (m+1)
  let mut checks := 0
  for start in [0,1,extent/2,extent-2,extent-1] do
    for seq in [0,1,sub/2,sub-2,sub-1].eraseDups do
      if seq ≥ sub then continue
      let key := first + start * sub + seq
      let v := unpackSeries key
      unless v.slope == m && v.start == 8*m+start && v.index == key &&
          v.tail.length == 5 && Stair.rank v.tail == seq && key < next do
        throw <| IO.userError "bands"
      for lo in [0,1,2226,2227] do
        check ((key+1)*2228+lo)
        checks := checks + 1
  IO.println s!"{m},{extent},{sub},{first},{next},{checks}"

end DZRankStudy

def main : IO Unit := do
  DZRankStudy.check 0
  DZRankStudy.check (count-1)
  for i in [:2228] do DZRankStudy.check i
  for (r,s,d) in triples do
    let f := column r s d Sharp.zeros
    let bits := Number.Cache.pack f
    for l in [:8] do
      unless lookup40 bits l == f l do throw <| IO.userError "roundtrip"
  IO.println "slope,starts,tails,first,next,checks"
  for t in [:27] do DZRankStudy.verify t
