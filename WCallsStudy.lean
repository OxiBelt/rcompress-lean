import RCompress.Algorithms.Waves.PreferenceTrace

open RCompress LZ.Wave

namespace WCallsStudy

def byKey (f : Nat → Nat) : Preference Nat where
  le a b := f a ≤ f b
  dec _ _ := inferInstance
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

def equality : Preference Nat where
  le := Eq
  dec _ _ := inferInstance
  refl _ := rfl
  trans := Eq.trans

def run (name : String) (g : Preference Nat) (xs : List Nat) : IO Unit := do
  let (kept,calls) := g.audit xs
  let base := byKey id
  let changed := calls.filter fun (x,y) => g.test x y != base.test x y
  unless kept == g.prune xs && calls.length == g.cost xs &&
      (changed != [] || base.audit xs == (kept,calls)) do throw <| IO.userError "replay"
  IO.println s!"{name},{xs.length},{kept.length},{calls.length},{calls.eraseDups.length},{changed.length}"

end WCallsStudy

def main : IO Unit := do
  IO.println "order,inputs,kept,tests,unique,disagree_ascending"
  for n in [0,1,2,5,11,23,32] do
    let xs := List.range n
    WCallsStudy.run "ascending" (WCallsStudy.byKey id) xs
    WCallsStudy.run "descending" (WCallsStudy.byKey (n-·)) xs
    WCallsStudy.run "equality" WCallsStudy.equality xs
    WCallsStudy.run "duplicates" (WCallsStudy.byKey (·%5)) (xs.map (·%3))
