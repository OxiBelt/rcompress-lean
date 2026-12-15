import RCompress.Algorithms.Waves.HistoryGraph

open RCompress LZ LZ.Wave Joint

namespace PHistoryStudy

def tally (a : Graph) (beginAt : Nat) :=
  (List.range' beginAt (a.input.size-beginAt)).foldl (fun z i =>
    (z.1+(a.visits i).length,z.2+(a.edges i).length)) (0,0)

def test (id : Nat) (v : Bytes) (depth : Nat) : IO Unit := do
  let h : Bytes := [0,1,0,1,1,1,0,1]
  let p : Limits := ⟨64,3,16⟩
  let full := (h++v).toArray
  let a := Graph.indexed p full 7 depth
  let g := StateExample.tariff
  let i := h.length
  let (visits,edges) := tally a i
  let size := Joint.Ring.horizon a i
  for b in [0,1,2,3,5,8,13,24,64] do
    let cut := HistoryGraph.clip p full 7 depth b
    let (used,compact) := tally cut i
    let k := Joint.Ring.horizon cut i
    let one := search g a 8 b i
    let two := Joint.Ring.search g cut 8 b i k
    unless used ≤ visits && compact ≤ edges && k ≤ size &&
        one.length == two.length && (one.map Solution.price).all (two.map Solution.price).contains &&
        two.all (fun x => x.run 8 b h == some v) do throw <| IO.userError "restriction"
    if v.length ≤ 7 then
      let original := (paths a i).filter (fun x => Rebase.required x ≤ b)
      unless original == paths cut i do throw <| IO.userError "routes"
    IO.println s!"{id},{depth},{b},{visits},{used},{edges},{compact},{size},{k},{two.length}"

end PHistoryStudy

def main : IO Unit := do
  IO.println "case,depth,cap,lookups,limited,edges,admitted,slots,limited_slots,solutions"
  let data : List Bytes := [[],[0,1,0,1,1,1],[1,1,1,1,1,1,0],List.replicate 40 1,
    (List.range 96).map (fun i => UInt8.ofNat ((i/7+i)%4)),
    (List.range 128).map (fun i => UInt8.ofNat ((i/19+i)%11))]
  for (xs,id) in data.zipIdx do
    for d in [1,4,16,64] do PHistoryStudy.test id xs d
