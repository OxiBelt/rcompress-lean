import RCompress.Formats.Zstd.Joint.AdmittedFrontier

open RCompress LZ LZ.Wave Zstd Zstd.Joined Stored Stored.Wire

namespace ZAdmittedStudy

def test (w : Nat) (v : Bytes) : IO (Nat × Nat × Nat) := do
  let r := Joined.Request.full v 17 w
  let n := v.length
  let products := if n ≤ 7 then Stored.Product.all r
    else (LZ.enumerate Group.limits [] v).map fun ts =>
      ((Stored.body ts).length,(Direct.plan w (Shortcut.program r.work.cap ts)).length)
  let coded := products.filterMap (fun (b,t) => if b ≤ 131072 then some (3+b,t) else none)
  let issues := (n+w-1)/w
  let plain := if v == List.replicate n (v.headD 0) then [(n+3,issues),(4,issues)]
    else [(n+3,issues)]
  let exact := Joint.Oracle.pareto (plain ++ coded)
  let plans := Wire.options Compact.boxes r
  let out := plans.map (fee r)
  unless out.length == exact.length && exact.all out.contains && !out.isEmpty &&
      plans.all (fun y => direct r y == some v) do throw <| IO.userError "block prices"
  let packed := plans.countP (fun y => match y with | .plain => false | .compressed _ => true)
  return (products.length,out.length,packed)

end ZAdmittedStudy

def main : IO Unit := do
  IO.println "n,width,sources,products_or_paths,efficient,coded"
  for n in [:8] do
    for w in [2,4,8] do
      let mut paths := 0
      let mut kept := 0
      let mut coded := 0
      for j in [:2^n] do
        let v := (List.range n).map (fun i => UInt8.ofNat (j/2^i%2))
        let (p,a,b) ← ZAdmittedStudy.test w v
        paths := paths+p
        kept := kept+a
        coded := coded+b
      IO.println s!"{n},{w},{2^n},{paths},{kept},{coded}"
  for n in [11,13,15] do
    for w in [2,4,8] do
      let v := (List.range n).map (fun i => UInt8.ofNat (i%4))
      let (p,a,b) ← ZAdmittedStudy.test w v
      IO.println s!"{n},{w},1,{p},{a},{b}"
