import RCompress.Formats.Deflate.Learned.LearnedWork

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],
    trained [.lit 0,.copy 1 9,.copy 3 10],Learned.dense]
  let history := [0,1,0,1,0,0,0,0]
  let data : List Bytes := [List.replicate 16 0,
    (List.range 16).map (fun i => UInt8.ofNat (i%2)),[0,0,0,1,0,1,0,1,0,0,1,1,0,0,0,1],
    [1,2,1,2,1,0,0,0,1,1,0,1,0,1,1,2]]
  IO.println "input,book,depth,probes,edges,gates,visits,suffix_only,early,prices"
  for (v,id) in data.zipIdx do
    for (b,k) in books.zipIdx do
      for d in [0,2,5,16] do
        let r : Learned.Request := ⟨history,v,19,d,4,16⟩
        let a := r.work.restricted
        let n := a.input.size
        let read (g : Tariff Unit Unit) := Joint.fetch n (Joint.build g a 4 16 v.length)
        let ra := read (b.tariff r)
        let rb := read (guardTariff b r)
        let mut old := 0
        let mut partialVisits := 0
        let mut new := 0
        let mut tests := 0
        let mut selected := 0
        let mut edges := 0
        for i in [history.length:n] do
          let xs := a.edges i
          let ys := admitted a 16 i
          let zs := ys.filter b.enabled
          let beforeV := Gate.visits 16 i ra xs
          let midway := Gate.visits 16 i rb ys
          let afterV := Gate.visits 16 i rb zs
          unless afterV ≤ midway && midway ≤ beforeV do throw <| IO.userError "visits"
          old := old+beforeV
          partialVisits := partialVisits+midway
          new := new+afterV
          edges := edges+xs.length
          tests := tests+ys.length
          selected := selected+zs.length
        let full := guarded b r
        let few := (sparse b r).map Solution.price
        unless full == baseline b r && full.length == few.length &&
            full.all (fun x => few.contains x.price) do throw <| IO.userError "cross"
        IO.println s!"{id},{k},{d},{tests},{edges},{selected},{old},{partialVisits},{new},{few.length}"
