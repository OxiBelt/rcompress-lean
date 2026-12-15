import RCompress.Algorithms.Waves.DirectGreedy

open RCompress LZ LZ.Wave

namespace DGreedyStudy

def all : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (all n).flatMap fun xs =>
    [Op.byte 6,.back 1,.back 2,.back 4].map (·::xs)

def test (w n : Nat) : IO Unit := do
  let menu := [Direct.mode w]
  let h := [1,2,3,4].map UInt8.ofNat
  let mut checked := 0
  let mut schedules := 0
  let mut ties := 0
  let mut issues := 0
  for xs in all n do
    let pool := allPlans menu xs
    let tasks := Direct.plan w xs
    let optimum := (pool.map List.length).min?
    unless pool.contains tasks && optimum == some tasks.length &&
        tasks.length == Direct.count w xs && perform menu h xs tasks == execute h xs do
      throw <| IO.userError "greedy"
    if (pool.countP (fun z => z.length == tasks.length)) > 1 then ties := ties+1
    checked := checked+1
    schedules := schedules+pool.length
    issues := issues+tasks.length
  IO.println s!"{w},{n},{checked},{schedules},{ties},{issues}"

end DGreedyStudy

def main : IO Unit := do
  IO.println "width,length,streams,plans,tied_streams,minimum_issues"
  for w in [1:7] do
    for n in [:7] do DGreedyStudy.test w n
