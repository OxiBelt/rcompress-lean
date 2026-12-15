import RCompress.Algorithms.Waves.BandFolding

open RCompress LZ LZ.Wave Shortcut.Bands

namespace WFoldRunStudy

def fingerprint (acc : Nat × Nat) (op : Op) :=
  let value := match op with
    | .byte x => 2*x.toNat
    | .back d => 2*d+1
  (acc.1+1,(acc.2*257+value)%65537)

def test (id : Nat) (ts : List Token) : IO Unit := do
  let mut probes := 0
  let mut packets := 0
  let mut bytes := 0
  let mut priced := 0
  let mut oracle := 0
  let f : Fee := fun m => 1+3*m.stages
  for c in [0,1,2,3,4,5,8,13,21,32,64] do
    let full := Shortcut.program c ts
    for cut in [:ts.length+1] do
      let chunks := [ts.take cut,[],ts.drop cut]
      let state := chunks.foldl (feed fingerprint c) (0,0)
      unless state == full.foldl fingerprint (0,0) do throw <| IO.userError "packets"
      packets := packets+1
    let menus : List (List Mode) := [[],[⟨0,1⟩],[⟨3,0⟩],[⟨4,1⟩,⟨5,0⟩],Profile.menu 3]
    for menu in menus do
      let ans := estimate c menu f ts
      unless ans == Local.Skip.estimate menu f full do throw <| IO.userError "estimator"
      if ans.isSome then priced := priced+1
      if full.length ≤ 5 then
        unless ans == (Wave.oracle menu f full).map (bill f) do throw <| IO.userError "oracle"
        oracle := oracle+1
      probes := probes+1
      bytes := bytes+full.length
  IO.println s!"{id},{packets},{probes},{priced},{bytes},{oracle}"

end WFoldRunStudy

def main : IO Unit := do
  IO.println "case,packet_folds,comparisons,available,expanded_positions,oracle"
  let data : List (List Token) := [[],[.lit 4],[.copy 1 4],[.copy 2 3,.lit 9,.copy 1 1],
    [.copy 1 200],[.copy 16 258],[.lit 9,.copy 3 60,.copy 13 27,.lit 7,.copy 1 51],
    [.copy 5 53,.copy 2 55,.copy 1 57]]
  for (ts,id) in data.zipIdx do WFoldRunStudy.test id ts
