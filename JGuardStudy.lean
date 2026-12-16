import RCompress.Algorithms.Waves.RestrictedTariff

open RCompress LZ Wave Wave.Joint

def permit (history : Nat) : Token → Bool
  | .lit b => b < 2
  | .copy d _ => d ≤ history

def typed : Tariff Bool Nat where
  initial := false
  offers t f := [⟨!f,t.size,t.size+1⟩,⟨f,0,2*t.size⟩]
  finish s := if s then none else some 3

def words : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let tail := words n
    [Token.lit 0,.lit 2,.copy 1 3,.copy 2 5].flatMap fun x => tail.map (x::·)

def main : IO Unit := do
  IO.println "length,allowance,paths,eligible,unfiltered,filtered"
  for n in [:6] do
    let all := words n
    for cap in [:3] do
      let limited := typed.restrict (permit cap)
      let mut good := 0
      let mut before := 0
      let mut afterCount := 0
      for ts in all do
        let xs := typed.all ts
        let ys := limited.all ts
        let yes := ts.all (permit cap)
        unless ys == (if yes then xs else []) do throw <| IO.userError "exact"
        if yes then good := good+1
        before := before+xs.length
        afterCount := afterCount+ys.length
      IO.println s!"{n},{cap},{all.length},{good},{before},{afterCount}"
