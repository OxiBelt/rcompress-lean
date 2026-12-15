import RCompress.Algorithms.Waves.BandWitness

open RCompress LZ LZ.Wave Rebase

namespace WPickPathStudy

def test (id r : Nat) (ts : List Token) : IO Unit := do
  let menu := Profile.menu r
  let budget := 128
  let h := (List.range 32).map UInt8.ofNat
  let p : Limits := ⟨128,3,258⟩
  let f : Fee := fun m => 2*m.stages+3
  let mut chosen := 0
  let mut tasks := 0
  for b in [0,3,5,7,9,12,16,24,32,64,128,256] do
    let tested := Folded.checked p h.length 512 ts menu f b budget
    unless tested == Policy.plan p h.length 512 ts menu f b budget do
      throw <| IO.userError "policy"
    if let .chosen z := tested then
      chosen := chosen+1
      tasks := tasks+z.tasks.length
  let mut checked := 0
  for g in [Profile.total,Profile.depth] do
    let reference := History.frontier g ts menu budget
    let fused := (Folded.histories g ts menu budget).output.reverse
    unless reference.map Label.price == fused.map Label.price &&
        reference.map Label.tasks == fused.map Label.tasks do
      throw <| IO.userError "witnesses"
    checked := checked+fused.length
  IO.println s!"{id},{2^r},{chosen},{tasks},{checked}"

end WPickPathStudy

def main : IO Unit := do
  IO.println "case,width,policies,tasks,pareto_plans"
  let inputs : List (List Token) := [[],[.lit 3],[.copy 1 40],[.lit 1,.copy 2 11,.copy 1 19],
    [.copy 9 52,.copy 5 32],[.copy 3 26,.lit 9,.copy 3 33,.copy 11 40]]
  for (ts,id) in inputs.zipIdx do
    for r in [:5] do WPickPathStudy.test id r ts
