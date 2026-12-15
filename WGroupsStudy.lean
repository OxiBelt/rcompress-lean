import RCompress.Algorithms.Waves.StageGroups

open RCompress RCompress.LZ LZ.Wave
namespace WGroupsStudy
open Uniform

def test (r n s : Nat) (expand : Bool) : IO Unit := do
  let gs := groups r n s
  let score := costGroups gs
  let live := gs.filter (·.count > 0)
  unless amount gs == n && score == (lower r n s,s) && gs.length ≤ 3 &&
      live.all (fun g => g.task.lanes > 0 && g.task.lanes ≤ 2^g.task.mode.stages) do
    throw <| IO.userError "summary"
  let switches := if expand then changes (openGroups gs) else changes (live.map Group.task)
  unless switches ≤ 2 do throw <| IO.userError "turns"
  if expand then
    unless openGroups gs == build r n s && switches == changes (live.map Group.task) do
      throw <| IO.userError "expansion"
  IO.println s!"{r},{n},{s},{score.1},{gs.length},{live.length},{switches},{expand}"

end WGroupsStudy

def main : IO Unit := do
  IO.println "r,bytes,stages,issues,descriptors,nonempty,changes,expanded"
  for r in [0,1,2,3,5,8,16] do
    for n in [0,1,2,7,31,32,33,127,258,1024,2^32,2^63-1,2^64,2^120+13] do
      let last := Profile.budget r n
      for s in [0,min 1 last,min (r+1) last,last/2,last-1,last].eraseDups do
        WGroupsStudy.test r n s (n ≤ 1024)
