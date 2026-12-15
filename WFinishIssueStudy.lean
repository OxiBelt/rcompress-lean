import RCompress.Algorithms.Waves.IssueFold

open RCompress LZ LZ.Wave Rebase

namespace WFinishIssueStudy

def digest (s : Nat × Nat) (x : UInt8) :=
  (s.1+1,(s.2*65537+x.toNat+s.1)%4294967291)

def test (ts : List Token) (id w : Nat) : IO Unit := do
  let menu : List Mode := [⟨w,0⟩,⟨w,1⟩]
  let h := (List.range 8).map UInt8.ofNat
  let some out := decode ⟨32,1,258⟩ h ts | throw <| IO.userError "invalid"
  let mut runs := 0
  let mut issues := 0
  let mut seeds := 0
  let mut peak := 0
  for c in [Rebase.required ts:7] do
    let xs := Shortcut.program c ts
    for tasks in allPlans menu xs do
      runs := runs+1
      issues := issues+tasks.length
      for s in [(0,0),(3,17)] do
        let state := Buffer.start c h tasks s
        let some done := xs.foldl (Buffer.push digest menu c) (some state)
          | throw <| IO.userError "execution"
        unless done.sink == out.foldl digest s && done.history == retain c (h++out) &&
            done.buffer.isEmpty && done.todo.isEmpty do throw <| IO.userError "state"
        peak := max peak done.history.length
        seeds := seeds+1
  IO.println s!"{id},{w},{runs},{issues},{seeds},{peak}"

end WFinishIssueStudy

def main : IO Unit := do
  IO.println "case,width,plans,issues,final_states,peak_history"
  let data : List (List Token) := [[],[.lit 66],[.copy 1 5],[.lit 1,.copy 1 4],
    [.copy 3 3,.copy 2 2],[.copy 1 2,.lit 19,.copy 4 3]]
  for (ts,id) in data.zipIdx do
    for w in [1,2,3,4,5,6] do WFinishIssueStudy.test ts id w
