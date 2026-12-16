import RCompress.Formats.Deflate.Learned.LearnedBreakEven

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned Deflate.Learned.Cost

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],
    trained [.lit 0,.copy 1 9,.copy 3 10],Learned.dense]
  let history := [0,1,0,1,0,0,0,0]
  let data : List Bytes := [List.replicate 16 0,
    (List.range 16).map (fun i => UInt8.ofNat (i%2)),[0,0,0,1,0,1,0,1,0,0,1,1,0,0,0,1],
    [1,2,1,2,1,0,0,0,1,1,0,1,0,1,1,2]]
  IO.println "input,book,depth,probes,saved_visits,saved_proposals,saved_comparisons,max_probe_visit,max_probe_unit,max_probe_heavy"
  let weights : List Weights := [⟨0,1,0,0⟩,⟨0,1,1,1⟩,⟨0,2,3,7⟩]
  for (v,id) in data.zipIdx do
    for (b,k) in books.zipIdx do
      for d in [0,2,5,16] do
        let r : Learned.Request := ⟨history,v,19,d,4,16⟩
        let a := r.work.restricted
        let n := a.input.size
        let read (g : Tariff Unit Unit) := Joint.fetch n (Joint.build g a 4 16 v.length)
        let ra := read (b.tariff r)
        let rb := read (guardTariff b r)
        let mut x : Counts := ⟨0,0,0,0⟩
        let mut y := x
        for i in [history.length:n] do
          let es := admitted a 16 i
          let old := Joint.expand (b.tariff r) a 4 16 i ra
          let new := Joint.expand (guardTariff b r) a 4 16 i rb
          x := plus x ⟨0,Gate.visits 16 i ra es,old.length,(Row.order Unit Unit).cost old⟩
          y := plus y ⟨es.length,Gate.visits 16 i rb (es.filter b.enabled),new.length,(Row.order Unit Unit).cost new⟩
        let mut line := s!"{id},{k},{d},{y.probes},{x.visits-y.visits},{x.proposals-y.proposals},{x.tests-y.tests}"
        for u in weights do
          let lim := gains u x y / y.probes
          let low := {u with probe := lim}
          let high := {u with probe := lim+1}
          unless y.probes > 0 && charge low y ≤ charge low x && charge high y > charge high x &&
              charge low x + overhead low x y == charge low y + gains low x y do
            throw <| IO.userError "threshold"
          line := line ++ s!",{lim}"
        IO.println line
