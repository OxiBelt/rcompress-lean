import RCompress.Algorithms.Waves.PreorderPruning

namespace WKeepStudy

abbrev Point := Nat × Nat × Nat

def g : RCompress.LZ.Wave.Preference Point where
  le x y := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1
  dec := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intros;omega

def tag (n kind i : Nat) : Point :=
  match kind with
  | 0 => (i,n-i,i)
  | 1 => (n-i,n-i,i)
  | 2 => (i,i,i)
  | 3 => (0,0,i)
  | 4 => (i%7,7-i%7,i)
  | _ => ((i*17+n)%19,(3*i*i+7*i+n)%23,i)

def test (n kind : Nat) : IO Unit := do
  let pool := (List.range n).map (tag n kind)
  let rows := g.prune pool
  let exact := (pool.filter fun x =>
    !pool.any (fun y => g.test y x && !g.test x y)).map (fun p => (p.1,p.2.1))
  let output := rows.map fun p => (p.1,p.2.1)
  unless output.length == exact.eraseDups.length && exact.all output.contains &&
      rows.all pool.contains do throw <| IO.userError "antichain"
  let work := g.cost pool
  unless work+n ≤ n*n && (kind != 0 || work+n == n*n) do throw <| IO.userError "bound"
  IO.println s!"{n},{kind},{rows.length},{work},{n*(n-1)}"

end WKeepStudy

def main : IO Unit := do
  IO.println "candidates,pattern,kept,comparisons,upper_bound"
  for n in (List.range 13)++[16,24,32,48,64,96] do
    for kind in [:6] do WKeepStudy.test n kind
