import RCompress.Algorithms.Waves.CeilingIntervals

open RCompress LZ LZ.Wave Rebase.Bounds

namespace WAxisStudy

def test (id : String) (w : Nat) (ts : List Token) (short : Bool) : IO Unit := do
  let lo := Rebase.required ts
  let stop := if short then 11 else 65
  let h := (List.range 32).map UInt8.ofNat
  let some output := decode ⟨64,1,258⟩ h ts | throw <| IO.userError "invalid"
  let mut saved := 0
  let mut classes := 0
  let mut oracle := 0
  let mut better := 0
  let mut largest := 0
  let cases := (List.range' lo (stop-lo)).map fun c => (c,signature w c ts,band w c stop ts)
  let options := if short then Rebase.all (stop-1) ts else []
  for (c,s,a,b) in cases do
    let raw := Shortcut.program c ts
    let chosen := Shortcut.program a ts
    unless lo ≤ a && a ≤ c && c < b && b ≤ stop &&
        Rebase.demand chosen == a && execute h chosen == some output do
      throw <| IO.userError "key"
    for (y,u,_,_) in cases do
      unless (s == u) == decide (a ≤ y ∧ y < b) do throw <| IO.userError "interval"
    if short then
      let prices := (options.filter fun r => r.map (Shortcut.clip w) == s).map Rebase.demand
      unless prices.min? == some a do throw <| IO.userError "all choices"
      oracle := oracle+prices.length
    if a == c then classes := classes+1
    let gain := Rebase.demand raw - a
    if gain > 0 then better := better+1
    saved := saved+gain
    largest := max gain largest
  IO.println s!"{id},{w},{cases.length},{classes},{oracle},{better},{saved},{largest}"

end WAxisStudy

def main : IO Unit := do
  IO.println "case,width,caps,classes,matching_programs,strict_reductions,total_saving,peak_saving"
  let data : List (String × List Token × Bool) :=
    [("empty",[],true),("unit",[.copy 1 6],true),
     ("mixed",[.copy 1 3,.lit 99,.copy 2 3],true),
     ("step",[.copy 1 5,.copy 4 3],true),
     ("rotated",[.copy 3 45,.lit 77,.copy 5 67,.copy 11 41],false),
     ("far",[.copy 2 68,.copy 19 63,.copy 17 49],false),
     ("unit_run",[.copy 1 130],false)]
  for (id,ts,short) in data do
    for w in [0,1,2,3,4,5,7,8,12,16,24,32] do WAxisStudy.test id w ts short
