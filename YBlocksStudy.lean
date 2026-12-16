import RCompress.Formats.Zstd.Reverse.ChoiceBlocks

open RCompress LZ Wave Zstd Backward Backward.Search Search.Wire

namespace YBlocksStudy

def test (w : Nat) (v : Bytes) : IO (Nat × Nat × Nat) := do
  let r : Search.Query := ⟨Joined.Request.full v 17 w,Zstd.initial⟩
  let n := v.length
  let products := if n ≤ 7 then Search.Product.raw r
    else (LZ.enumerate Group.limits [] v).flatMap fun ts =>
      let issues := (Direct.plan w (Shortcut.program r.task.work.cap ts)).length
      (assignments r.start (asks 0 ts)).map fun (vs,_) =>
        ((Search.serialize ts vs).length,issues)
  let coded := products.filterMap (fun (b,t) => if b ≤ 131072 then some (3+b,t) else none)
  let issues := (n+w-1)/w
  let plain := if v == List.replicate n (v.headD 0) then [(n+3,issues),(4,issues)]
    else [(n+3,issues)]
  let exact := Joint.Oracle.pareto (plain ++ coded)
  let plans := Wire.options Search.baseline r
  let out := plans.map (fee r)
  unless out.length == exact.length && exact.all out.contains && !out.isEmpty &&
      plans.all (fun y => direct r y == some v) do throw <| IO.userError "block prices"
  let packed := plans.countP (fun y => match y with | .plain => false | .compressed _ => true)
  return (products.length,out.length,packed)

end YBlocksStudy

def main : IO Unit := do
  IO.println "n,width,sources,products_or_assignments,efficient,coded"
  for n in [:8] do
    for w in [2,4,8] do
      let mut paths := 0
      let mut kept := 0
      let mut coded := 0
      for j in [:2^n] do
        let v := (List.range n).map (fun i => UInt8.ofNat (j/2^i%2))
        let (p,a,b) ← YBlocksStudy.test w v
        paths := paths+p
        kept := kept+a
        coded := coded+b
      IO.println s!"{n},{w},{2^n},{paths},{kept},{coded}"
  for n in [11,13,15,16] do
    for w in [2,4,8] do
      let v := (List.range n).map (fun i => UInt8.ofNat (i%4))
      let (p,a,b) ← YBlocksStudy.test w v
      IO.println s!"{n},{w},1,{p},{a},{b}"
