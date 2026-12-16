import RCompress.Formats.Zstd.Joint.SuppliedPrefix

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,length,width,rows,labels,min_payload,max_payload"
  let data : List Bytes := [[],List.replicate 10 1,(List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 18).map (fun i => UInt8.ofNat ((i+i/3)%2))]
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,17,3,w,24⟩
      let n := v.length
      let u := Alphabet.single v
      let tab := (Compact.selector r).build (n+1) (n+1)
      let mut checked := 0
      let mut lo := 100000
      let mut hi := 0
      for i in [:n+1] do
        for x in tab.read [] (i+1) do
          let ts := Compact.Context.supply (v.take i) x.tokens
          let due := x.code.bits + Compact.Context.complete u x.code.state
          unless LZ.decode Group.limits [] ts == some v &&
              due == Stored.amount u ts && due/8 == (Stored.body ts).length do
            throw <| IO.userError "completion"
          checked := checked+1
          lo := min lo (due/8)
          hi := max hi (due/8)
      IO.println s!"{id},{n},{w},{n+1},{checked},{lo},{hi}"
