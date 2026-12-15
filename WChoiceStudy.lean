import RCompress.Algorithms.Waves.VerifiedChoice

open RCompress LZ LZ.Wave Rebase

namespace WChoiceStudy

def lex (x y : Nat × Nat) := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2))

def test (id : Nat) (ts : List Token) (top : Nat) : IO Unit := do
  let h := (List.range 8).map UInt8.ofNat
  let some output := decode ⟨32,1,258⟩ h ts | throw <| IO.userError "input"
  let menus : List (List Mode) := [[],[⟨3,0⟩],[⟨2,0⟩,⟨4,1⟩]]
  let mut charges := 0
  let mut programs := 0
  let mut tested := 0
  let mut accepted := 0
  let mut total := 0
  for menu in menus do
    let options := Rebase.all top ts
    programs := programs+options.length
    let raw := options.flatMap fun xs =>
      (allPlans menu xs).map fun us => (demand xs,us)
    for base in [0,3] do
      let f : Fee := fun m => if m.stages == 0 then base else 4
      let prices := raw.map fun x => (x.1,bill f x.2)
      charges := charges+prices.length
      for budget in [0,1,3,4,5,6,7,8,10,12,15,20] do
        tested := tested+1
        let affordable := prices.filter fun x => decide (x.2 ≤ budget)
        match Policy.choose ts menu f budget top with
        | none => unless affordable.isEmpty do throw <| IO.userError "missing"
        | some z =>
          let pair := (z.history,z.price)
          unless affordable.contains pair && !affordable.any (lex · pair) &&
              demand (z.ops ts) == z.history && z.run menu h ts == some output &&
              z.price == bill f z.tasks do throw <| IO.userError "choice"
          accepted := accepted+1
          total := total+z.tasks.length
  IO.println s!"{id},{top},{programs},{charges},{tested},{accepted},{total}"

end WChoiceStudy

def main : IO Unit := do
  IO.println "case,limit,program_menu_pairs,charges,queries,accepted,tasks"
  let inputs : List (List Token) := [[],[.lit 3],[.copy 1 5],[.copy 3 2,.copy 1 3],
    [.lit 9,.copy 1 2,.copy 2 2],[.copy 2 3,.copy 2 3],[.lit 2,.lit 8,.copy 5 3]]
  for (ts,id) in inputs.zipIdx do
    for top in [:7] do WChoiceStudy.test id ts top
