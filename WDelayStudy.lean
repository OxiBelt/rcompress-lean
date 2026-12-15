import RCompress.Algorithms.Waves.IssueLatency

open RCompress LZ LZ.Wave Rebase

namespace WDelayStudy

def test (id : Nat) (ts : List Token) (w : Nat) : IO Unit := do
  let h := [2,3,5,7,11,13].map UInt8.ofNat
  let menu : List Mode := [⟨w,0⟩,⟨w,1⟩]
  let cap := 6
  let xs := Shortcut.program cap ts
  let mut tested := 0
  let mut checks := 0
  let mut instant := 0
  let mut tight := 0
  let mut worst := 0
  for tasks in allPlans menu xs do
    let mut state := some (Buffer.start cap h tasks 0)
    let mut peak := 0
    let mut i := 0
    for op in xs do
      state := Buffer.push Buffer.count menu cap state op
      let some q := state | throw <| IO.userError "push"
      i := i+1
      unless q.sink+q.count == i do throw <| IO.userError "commits"
      peak := max peak (i-q.sink)
      checks := checks+1
    unless peak == Buffer.lag tasks && peak < w do throw <| IO.userError "maximum"
    if peak == 0 then instant := instant+1
    if peak+1 == w then tight := tight+1
    worst := max worst peak
    tested := tested+1
  IO.println s!"{id},{w},{tested},{checks},{instant},{tight},{worst}"

end WDelayStudy

def main : IO Unit := do
  IO.println "case,width,plans,pushed_operands,no_delay,tight,max_lag"
  let data : List (List Token) := [[],[.copy 1 5],[.lit 9,.copy 1 4],
    [.copy 3 2,.copy 1 2,.lit 42],[.copy 5 3,.copy 2 3]]
  for (ts,id) in data.zipIdx do
    for w in [1:7] do WDelayStudy.test id ts w
