import RCompress.Formats.Zstd.Joint.PendingOptimum

open RCompress LZ LZ.Wave Zstd Zstd.Joined Pending Policy

namespace ZFitStudy

def trial (v : Bytes) (id k : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,17,3,k+1,16⟩
  if small : r.source.length ≤ 131072 then
    let wide : 0 < r.width := Nat.succ_pos _
    let bs := workload r small wide
    let costs := (List.range 74).map (price bs)
    let original := solve r direct
    for fee in [0,1,2,4,8,16,32,64] do
      let f := fit fee bs
      let exact := loss fee bs f
      let cutoff := ((costs.map (weighted fee)).min?).getD 0
      let lower := (bs.map fun b =>
        (List.range 74).foldl (fun z j => min z (weighted fee (b.point j)))
          (weighted fee (b.point 0))).sum
      unless exact == lower && exact ≤ cutoff && run r small wide f == original do
        throw <| IO.userError "optimality"
      let changes := (bs.filter (fun b => f b.horizon == 0)).length
      IO.println s!"{id},{v.length},{k+1},{fee},{cutoff},{exact},{cutoff-exact},{changes}"
  else throw <| IO.userError "oversize"

end ZFitStudy

def main : IO Unit := do
  IO.println "workload,n,width,merge_fee,threshold_opt,horizon_opt,gain,merge_choices"
  let data : List Bytes := [[],List.replicate 24 0,
    (List.range 32).map (fun i => UInt8.ofNat (i%5)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 64).map (fun i => UInt8.ofNat (i/12)),
    (List.range 89).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in data.zipIdx do
    for k in [3,7] do ZFitStudy.trial v id k
