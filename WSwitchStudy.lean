import RCompress.Algorithms.Waves.SetupChoice

open RCompress LZ LZ.Wave Shortcut.Bands Setup

namespace WSwitchStudy

def prices (f : Fees) (c : Nat) : List Token → List Nat
  | [] => [0]
  | .lit _::ts => prices f c ts
  | .copy d n::ts =>
    (prices f c ts).flatMap fun k => [n*f.byte+k, (bands c d n).length*f.run+k]

def test (id : Nat) (ts : List Token) (f : Fees) : IO Unit := do
  let saved := ts.map (save f)
  let mut direct := 0
  let mut grouped := 0
  let mut choice := 0
  let mut wins := 0
  let mut rivals := 0
  let mut policies := 0
  for c in [Rebase.required ts:65] do
    let pool := prices f c ts
    let expected := Shortcut.program c ts
    let out := (saved.foldl (Setup.issue (fun acc op => op::acc) c) []).reverse
    unless expected == out do throw <| IO.userError "bytes"
    let cost := total f c ts
    let one := pool.headD 0
    let two := pool.getLast?.getD 0
    unless pool.min? == some cost do throw <| IO.userError "dispatch"
    if cost < min one two then wins := wins+1
    direct := direct+one
    grouped := grouped+two
    choice := choice+cost
    policies := policies+1
    rivals := rivals+pool.length
  IO.println s!"{id},{f.byte},{f.run},{policies},{rivals},{direct},{grouped},{choice},{wins}"

end WSwitchStudy

def main : IO Unit := do
  IO.println "case,byte_cost,run_cost,probes,rivals,byte_total,run_total,adaptive_total,strict_mixed"
  let data : List (List Token) := [[],[.lit 2],[.copy 1 128],
    [.copy 1 5,.copy 3 11,.copy 5 37,.copy 7 55],
    [.copy 4 11,.lit 9,.copy 1 42,.copy 12 85,.copy 2 8,.copy 1 3],
    [.copy 1 3,.copy 1 3,.copy 1 3,.copy 5 21,.copy 6 40,.copy 9 10]]
  let fees : List Fees := [⟨0,0⟩,⟨0,3⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,⟨1,4⟩,⟨2,7⟩,⟨1,9⟩]
  for (ts,id) in data.zipIdx do
    for f in fees do WSwitchStudy.test id ts f
