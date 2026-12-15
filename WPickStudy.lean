import RCompress.Algorithms.Waves.QuotientIndex

open RCompress LZ LZ.Wave Rebase.Uniform

namespace WPickStudy

def test (n : Nat) : IO Unit := do
  let mut simple := 0
  let mut indexed := 0
  let mut count := 0
  for base in [1,2,5,17,64,n,n+1] do
    let g : Curve := ⟨n,base⟩
    for top in [0,1,n.sqrt,2*n.sqrt,n/2,n,n+1] do
      let xs := g.list top
      let dense := (g.dense top).map fun k => (k,g.fee k)
      unless xs == dense && xs.length == g.rank top do throw <| IO.userError "frontier"
      for (k,b) in xs do
        let i := g.rank k
        unless xs[i-1]? == some (k,b) && g.point i == (k,b) &&
            rounds b n == k do throw <| IO.userError "lookup"
      simple := simple+top
      indexed := indexed+xs.length
      count := count+1
  IO.println s!"{n},{count},{simple},{indexed}"

def sparse : IO Unit := do
  for exponent in [24,32,48,64,128] do
    let s := 2^exponent
    let g : Curve := ⟨s*(s+2),1⟩
    let high := g.rank g.mass
    unless high == 2*s+1 do throw <| IO.userError "large rank"
    for i in [1,2,s-1,s,s+1,s+2,high/2,high-1,high] do
      let (k,b) := g.point i
      unless g.rank k == i && g.record k && g.fee k == b do
        throw <| IO.userError "large point"

end WPickStudy

def main : IO Unit := do
  WPickStudy.sparse
  IO.println "mass,curves,dense_visits,indexed_pairs"
  for n in (List.range' 1 64)++[127,255,258,511,1023,4095,65535,131072] do
    WPickStudy.test n
