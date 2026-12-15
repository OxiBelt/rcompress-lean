import RCompress.Algorithms.Waves.ShortcutPlan

open RCompress LZ LZ.Wave Rebase

namespace WDecideStudy

def test (id : Nat) (ts : List Token) (r : Nat) : IO Unit := do
  let menu := Profile.menu r
  let f : Fee := fun m => if m.stages == 2 then 3 else 2*m.stages+2
  let mut checks := 0
  let mut probes := 0
  let mut full := 0
  let mut peak := 0
  let mut possible := 0
  let mut smallest := 2^40
  let w := 2^r
  for high in [0,1,3,7,13,32,65,256,2^32] do
    let lo := required ts
    let top := min high (max lo (2*w-2))
    let costs := (List.range' lo (top+1-lo)).map fun c =>
      (Local.plan menu f (Shortcut.program c ts)).map DP.Path.cost
    for b in [0,1,2,3,5,7,10,12,17,25,40,65,128,1024] do
      let index := costs.findIdx fun x => x.any (· ≤ b)
      let expect := if index < costs.length then some (lo+index) else none
      let (result,k) := Policy.query ts menu f b high
      unless result == expect && k ≤ r+1 do throw <| IO.userError "range"
      if let some c := result then
        possible := possible+1
        smallest := min smallest c
      checks := checks+1
      probes := probes+k
      peak := max peak k
      full := full+costs.length
  let value := if possible == 0 then "-" else toString smallest
  IO.println s!"{id},{w},{checks},{possible},{value},{full},{probes},{peak}"

end WDecideStudy

def main : IO Unit := do
  IO.println "case,width,queries,possible,smallest,reference_positions,probes,peak"
  let data : List (List Token) :=
    [[],[.lit 1],[.copy 1 29],[.copy 2 41,.copy 5 13],
     [.lit 3,.copy 7 33,.lit 6,.copy 2 19],[.copy 61 42,.copy 3 16]]
  for (ts,i) in data.zipIdx do
    for r in [:6] do WDecideStudy.test i ts r
