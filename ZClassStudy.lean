import RCompress.Formats.Zstd.Joint.BitClasses

open RCompress LZ LZ.Wave Zstd Zstd.Joined

namespace ZClassStudy

def test (n : Nat) : IO Unit := do
  let mut states := 0
  let mut maximum := 0
  let mut checked := 0
  for p in [:n+1] do
    for l in [:4] do
      for m in [:3] do
        for last in [true,false] do
          if last && l != 0 then continue
          let state := Late.pending l m p last
          let k := code state
          unless k < 2^21 && restore k == state do throw <| IO.userError "key"
          maximum := max maximum k
          states := states+1
  unless states == 15*(n+1) && maximum == states do throw <| IO.userError "count"
  if n ≤ 32 then
    let v := (List.range n).map (fun i => UInt8.ofNat (i%3))
    let a := Graph.indexed Group.limits v.toArray 9 6
    let table := Joint.build Joined.machine.tariff a 8 64 n
    for i in [:n+1] do
      let row := Joint.fetch n table i
      for x in row do
        unless code x.code.state ≤ 15*(n-i+1) do throw <| IO.userError "labels"
      unless row.length ≤ (15*(n-i+1)+1)*((n-i+1)*8) do throw <| IO.userError "capacity"
      checked := checked+row.length
  IO.println s!"{n},{states+1},{maximum},{checked}"

end ZClassStudy

def main : IO Unit := do
  IO.println "limit,syntactic_keys,largest,checked_labels"
  for n in [0,1,3,6,10,16,24,32,255,4095,131072] do ZClassStudy.test n
