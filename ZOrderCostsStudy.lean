import RCompress.Formats.Zstd.Joint.KeyFrontier

open RCompress Zstd.Joined.Stored.Compact.Layout Octets Plane

namespace ZOrderCostsStudy

def maskKey (n : Nat) : Word :=
  BitVec.ofNat 40 (((List.range 5).map fun i => (n/2^i%2)*256^i).sum)

def job (seed : Nat) : Job :=
  let xs := ((List.range (10+seed%29)).map fun i =>
    maskKey ((i^3+3*i+2*seed*i^2+seed*17)%31+1)).toArray
  ⟨columns xs,Octets.split 0,List.range xs.size⟩

def label : Plane → String
  | .a => "a"
  | .b => "b"
  | .c => "c"
  | .d => "d"
  | .e => "e"

def test (jobs : List Job) (id w : Nat) : IO Unit := do
  let selected := Plane.frontier jobs (fun n => n) (compact w)
  let candidates := (Plane.menu.map (costs w jobs)).eraseDups
  let exact := candidates.filter fun (x,y) =>
    !candidates.any (fun (i,j) => i ≤ x && j ≤ y && (i < x || j < y))
  unless selected.length == exact.length && selected.all (fun ps => exact.contains (costs w jobs ps)) do
    throw <| IO.userError "Pareto"
  for ps in selected do
    let (x,y) := costs w jobs ps
    let name := String.join (ps.map label)
    IO.println s!"{id},{w},{name},{x},{y},{candidates.length},{selected.length}"

end ZOrderCostsStudy

def main : IO Unit := do
  IO.println "case,width,order,reads,batches,distinct,frontier"
  for i in [:36] do
    for w in [2,4,8] do
      ZOrderCostsStudy.test [ZOrderCostsStudy.job i] i w
  for w in [2,4,8] do
    let xs : Array Word := #[257,258,259,256,65537,65538,65539,65536]
    let t : Job := ⟨columns xs,Octets.split 0,List.range xs.size⟩
    ZOrderCostsStudy.test [t] 36 w
    ZOrderCostsStudy.test [t,ZOrderCostsStudy.job 1,ZOrderCostsStudy.job 2] 37 w
