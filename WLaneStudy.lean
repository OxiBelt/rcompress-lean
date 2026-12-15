import RCompress.Algorithms.Waves.SymbolicLanes

open RCompress RCompress.LZ LZ.Wave
namespace WLaneStudy

def alphabet : List Op := [.byte 17,.back 1,.back 2,.back 3,.back 5]

def words : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let old := words n
    alphabet.flatMap fun a => old.map (a::·)

def trial (h : Bytes) (n : Nat) : IO Unit := do
  let mut count := 0
  let mut accepted := 0
  let mut complete := 0
  let mut prior := 0
  let mut lanes := 0
  let mut values := 0
  for xs in words n do
    count := count+1
    let some out := execute h xs | continue
    accepted := accepted+1
    let ops := compile xs
    let answer := issue h ops
    let mut safe := true
    for (a,i) in ops.zipIdx do
      let some b := a.read h out | throw <| IO.userError "bad source"
      unless out[i]? == some b do throw <| IO.userError "equation"
      match a with
      | .lane j =>
        unless j < i do throw <| IO.userError "noncausal"
        lanes := lanes+1
      | .literal _ => values := values+1
      | .history _ => prior := prior+1
      if let some (.back d) := xs[i]? then
        if d ≤ i then safe := false
    unless answer == (if safe then some out else none) do throw <| IO.userError "class"
    if safe then complete := complete+1
  IO.println s!"{h.length},{n},{count},{accepted},{complete},{values},{prior},{lanes}"

end WLaneStudy

def main : IO Unit := do
  IO.println "preset,width,tried,accepted,one_gather,literals,history,internal"
  for n in [:8] do
    for h in [[],[3],[3,4,7],[11,13,17,19,23]] do WLaneStudy.trial h n
