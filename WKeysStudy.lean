import RCompress.Algorithms.Waves.HistoryEvents

open RCompress LZ LZ.Wave Rebase.Bounds

namespace WKeysStudy

def test (id : String) (w : Nat) (ts : List Token) : IO Unit := do
  let top := 2^32-1
  let ks := keys w top ts
  let small := min top (max (Rebase.required ts) (2*w-2))
  let mut previous := none
  let mut expected : Array Nat := #[]
  for c in [Rebase.required ts:small+1] do
    let s := signature w c ts
    if previous != some s then expected := expected.push c
    previous := some s
  unless expected.toList == ks && ks.length ≤ max w 1 do throw <| IO.userError "keys"
  for c in ks do
    unless Rebase.demand (Shortcut.program c ts) == c do throw <| IO.userError "actual"
  let last := ks.getLast?.getD 0
  unless signature w last ts == signature w top ts do throw <| IO.userError "final"
  IO.println s!"{id},{w},{Rebase.required ts},{small},{ks.length},{last},{top}"

end WKeysStudy

def main : IO Unit := do
  IO.println "case,width,required,dense_stop_inclusive,classes,final_key,ceiling"
  let data : List (String × List Token) :=
    [("literal",[.lit 7]),("unit",[.copy 1 140]),("gap",[.copy 57 135]),
     ("mixed",[.copy 3 65,.lit 3,.copy 11 120,.copy 17 77]),
     ("long_base",[.copy 1 79,.copy 220 4]),
     ("sweep",(List.range' 1 24).map (fun d => .copy d (25+d)))]
  for (id,ts) in data do
    for w in [0,1,2,3,4,6,8,11,16,24,32,47,64,96,128] do WKeysStudy.test id w ts
