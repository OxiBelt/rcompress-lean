import RCompress.Formats.Zstd.Joint.ResidualSpace

open RCompress LZ Wave Zstd Zstd.Joined Stored Stored.Compact

def main : IO Unit := do
  IO.println "case,n,at,remaining,coding_bound,row_bound,states,labels"
  let cases : List Bytes := [List.replicate 12 0,
    (List.range 15).map (fun k => UInt8.ofNat (k%4)),
    (List.range 20).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in cases.zipIdx do
    let n := v.length
    let r : Joined.Request := ⟨v,13,3,4,24⟩
    let u := Alphabet.single v
    let rows := (Compact.selector r).build (n+1) (n+1)
    for i in [:n+1] do
      let live := rows.read [] (i+1)
      let distinct := (live.map (·.code.state)).eraseDups.length
      let bound := countKeys u i (n-i)
      let total := bound*((n-i+1)*r.width)
      unless distinct ≤ bound && live.length ≤ total &&
          live.all (fun x => Packed.unpack i (Packed.pack x.code.state) == x.code.state) do
        throw <| IO.userError "occupancy"
      IO.println s!"{id},{n},{i},{n-i},{bound},{total},{distinct},{live.length}"
