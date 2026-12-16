import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Algorithms.Waves.GatedTable

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "history,model,depth,positions,full_entries,kept"
  let v : Bytes := [0,0,1,1,1,1,0,0,1,0,0,1,0,0,1]
  for h in [[],[1,0],[1,0,0,1,1,0]] do
    for (b,id) in [trained [],trained [.lit 0,.lit 1,.copy 1 3],
        trained [.lit 0,.lit 1,.copy 3 3,.copy 3 6],Learned.dense].zipIdx do
      for d in [0,1,4,8] do
        let r : Learned.Request := ⟨h,v,7,d,4,8⟩
        let g := r.work.restricted
        let before := Joint.build (b.tariff r) g 4 8 v.length
        let after := Joint.build (guardTariff b r) g 4 8 v.length
        unless after == before.map (fun row => row.filter (Gate.test b.enabled)) do
          throw <| IO.userError "equality"
        let amount := (before.toList.map List.length).sum
        let kept := (after.toList.map List.length).sum
        IO.println s!"{h.length},{id},{d},{after.size},{amount},{kept}"
