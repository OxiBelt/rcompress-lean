import RCompress.Formats.Zstd.Joint.PendingPolicy

open RCompress LZ LZ.Wave Zstd Zstd.Joined Pending Policy

namespace ZPolicyStudy

def trial (v : Bytes) (id k : Nat) : IO Unit := do
  let r : Joined.Request := ⟨v,17,3,k+1,16⟩
  if small : r.source.length ≤ 131072 then
    let bs := workload r small (Nat.succ_pos _)
    let pts := (List.range 90).map (price bs)
    let efficient := pts.eraseDups.filter fun (x,y) =>
      !pts.any (fun (a,b) => a ≤ x && b ≤ y && (a < x || b < y))
    let kept := frontier bs
    unless efficient.length == kept.length && kept.all (fun j => efficient.contains (price bs j)) do
      throw <| IO.userError "grid"
    for j in kept do
      let (p,m) := price bs j
      IO.println s!"{id},{v.length},{k+1},{j},{p},{m}"
  else throw <| IO.userError "oversize"

end ZPolicyStudy

def main : IO Unit := do
  IO.println "workload,n,width,cutoff,price_probes,merge_setups"
  let data : List Bytes := [[],List.replicate 24 0,
    (List.range 32).map (fun i => UInt8.ofNat (i%5)),
    (List.range 48).map (fun i => UInt8.ofNat ((i*i+i/7)%2)),
    (List.range 64).map (fun i => UInt8.ofNat (i/12)),
    (List.range 89).map (fun i => UInt8.ofNat ((i+i/9)%3))]
  for (v,id) in data.zipIdx do
    for k in [3,7] do ZPolicyStudy.trial v id k
