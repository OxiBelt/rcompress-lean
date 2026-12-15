import RCompress.Algorithms.Waves.CeilingSearch

open RCompress LZ LZ.Wave

namespace WSkipStudy

def test (w d : Nat) : IO Unit := do
  let menu : List Mode := [⟨w,0⟩,⟨w,1⟩,⟨w,2⟩]
  let fee : Fee := fun m => 3+2*m.stages
  let mut queries := 0
  let mut witness := "-"
  let mut standard := 0
  let mut grouped := 0
  let mut wins := 0
  let mut losses := 0
  let mut biggest := 0
  for tail in [1,d,3,7] do
    let ts : List Token := [.copy d (2*w+3),.lit 1,.copy tail (3*w+1)]
    let lo := Rebase.required ts
    let top := max lo (2*w-2)
    let costs := ((List.range' lo (top+1-lo)).map fun c =>
      (Local.plan menu fee (Shortcut.program c ts)).map DP.Path.cost)
    for b in [0,15,18,20,22,24,26,28,30,32,34,38,42,51,62,77,110,200,500] do
      let expected := lo + costs.findIdx (fun x => x.any (· ≤ b))
      let (s,a) := Rebase.Search.first (Rebase.affordable ts menu fee b) lo (top+1)
      let (k,j) := Rebase.select w top ts menu fee b
      unless k == s && k == expected && j ≤ 6 do throw <| IO.userError "jump"
      queries := queries+1
      standard := standard+a
      grouped := grouped+j
      if j < a then wins := wins+1
      if j > a then
        if losses == 0 then witness := s!"{tail}/{b}/{k}/{a}/{j}"
        losses := losses+1
      biggest := max biggest (a-j)
  IO.println s!"{w},{d},{queries},{standard},{grouped},{wins},{losses},{biggest},{witness}"

end WSkipStudy

def main : IO Unit := do
  IO.println "width,distance,queries,ordinary,interval,fewer,more,max_steps_saved,first_loss_tail_budget_answer_plain_interval"
  for w in [2,3,4,5,7,8,11,13,16,24,32] do
    for d in [1,2,3,4,5,7,9,11,13,17,19,23] do WSkipStudy.test w d
